import Cells
namespace Square11.Geometry
set_option maxHeartbeats 1200000
theorem nearest (c : Config) (p : Pt) (q : Q p) : ∃ i, Cell c i p := by
  obtain ⟨i,_,h⟩ := Finset.exists_min_image Finset.univ (fun j => D p (c j)) Finset.univ_nonempty
  exact ⟨i,q,fun j => h j (Finset.mem_univ j)⟩

theorem strictMid {c : Config} (cl : Clean c 11) {i : Idx} {x y t : ℝ}
    (lt : x < y) (u : Cell c i (x,t)) (v : Cell c i (y,t)) :
    ∀ j : Idx, i ≠ j → D ((x+y)/2,t) (c i) < D ((x+y)/2,t) (c j) := by
  intro j ne
  have f := u.2 j
  have g := v.2 j
  by_contra! z
  have t1 : D (x,t) (c i) = D (x,t) (c j) := by
    simp only [D] at f g z ⊢
    linarith only [f,g,z]
  have t2 : D (y,t) (c i) = D (y,t) (c j) := by
    simp only [D] at f g z ⊢
    linarith only [f,g,z]
  have k := line_diff t1 t2
  simp only [sub_self,mul_zero,add_zero] at k
  exact (mul_ne_zero (sub_ne_zero.mpr (xinj cl ne)) (sub_ne_zero.mpr lt.ne)) k

theorem extend {c : Config} (cl : Clean c 11) {i : Idx} {t : ℝ} (w : Wide c i t) :
    ∃ e : ℝ, 0 < e ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |s-t|<e → Alive c i s := by
  classical
  obtain ⟨x,y,l,h,g⟩ := w
  let m := (x+y)/2
  let ray : ℝ → Pt := fun s => (m,s)
  have cc : Continuous ray := continuous_const.prodMk continuous_id
  let S : Idx → Set ℝ := fun j => if i=j then Set.univ else {s | D (ray s) (c i)<D (ray s) (c j)}
  have op : IsOpen (⋂ j, S j) := by
    apply isOpen_iInter_of_finite
    intro j;unfold S;split
    · exact isOpen_univ
    · exact isOpen_lt ((CD _).comp cc) ((CD _).comp cc)
  have ht : t ∈ ⋂ j, S j := by
    apply Set.mem_iInter.mpr;intro j
    unfold S;split
    · exact Set.mem_univ _
    · exact strictMid cl l h g j (by assumption)
  obtain ⟨e,he,f⟩ := Metric.isOpen_iff.mp op t ht
  refine ⟨e,he,?_⟩
  intro s u v k
  have hh := Set.mem_iInter.mp (f (show s ∈ Metric.ball t e by rwa [Metric.mem_ball,Real.dist_eq]))
  have xm : 0 ≤ x := h.1.1
  have ym : y ≤ 1 := g.1.2.1
  refine ⟨m,⟨show 0 ≤ m by dsimp [m];linarith,show m ≤ 1 by dsimp [m];linarith,u,v⟩,?_⟩
  intro j
  by_cases ne : i=j
  · rw [ne]
  · have h' := hh j
    dsimp [S] at h'
    rw [if_neg ne] at h'
    exact le_of_lt h'

theorem thinEnds {c : Config} (cl : Clean c 11) (l : Life c) {i : Idx} {t : ℝ}
    (h : Wide c i t) :
    (0<t → l.start i < t) ∧ (t<1 → t < l.stop i) := by
  obtain ⟨x,y,hxy,a,b⟩ := h
  have ht := (l.alive i t).mp ⟨x,a⟩
  have h1 := l.valid i
  obtain ⟨e,he,f⟩ := extend cl (show Wide c i t from ⟨x,y,hxy,a,b⟩)
  constructor
  · intro hp
    obtain ⟨v,hv,gv⟩ := exists_between (show max 0 (t-e) < t by simp [hp,he])
    rw [max_lt_iff] at hv
    have r := (l.alive i v).mp (f v hv.1.le (by linarith) (abs_lt.mpr ⟨by linarith, by linarith⟩))
    exact lt_of_le_of_lt r.1 gv
  · intro hp
    obtain ⟨v,hv,gv⟩ := exists_between (show t < min 1 (t+e) by simp [hp,he])
    rw [lt_min_iff] at gv
    have r := (l.alive i v).mp (f v (by linarith) gv.1.le (abs_lt.mpr ⟨by linarith,by linarith⟩))
    exact lt_of_lt_of_le hv r.2

theorem someWide {c : Config} (cl : Clean c 11) (i : Idx) : Wide c i (c i).2 := by
  classical
  let m := (c i).2
  let ray : ℝ → Pt := fun s => (s,m)
  have cc : Continuous ray := continuous_id.prodMk continuous_const
  let S : Idx → Set ℝ := fun j => if i=j then Set.univ else {s | D (ray s) (c i)<D (ray s) (c j)}
  have op : IsOpen (⋂ j, S j) := by
    apply isOpen_iInter_of_finite
    intro j;unfold S;split
    · exact isOpen_univ
    · exact isOpen_lt ((CD _).comp cc) ((CD _).comp cc)
  have ht : (c i).1 ∈ ⋂ j, S j := by
    apply Set.mem_iInter.mpr;intro j
    unfold S;split
    · exact Set.mem_univ _
    · change D (c i) (c i) < D (c i) (c j)
      have dx := sq_pos_of_ne_zero (sub_ne_zero.mpr (xinj cl (i:=i) (j:=j) (by assumption)))
      simp only [D,sub_self];nlinarith [sq_nonneg ((c i).2-(c j).2)]
  obtain ⟨e,he,f⟩ := Metric.isOpen_iff.mp op _ ht
  obtain ⟨u,v,l,r⟩ := cl.int i i.isLt
  obtain ⟨y,a,b⟩ := exists_between (show (c i).1 < min 1 ((c i).1+e) by simp [v,he])
  rw [lt_min_iff] at b
  have hh := Set.mem_iInter.mp (f (show y ∈ Metric.ball (c i).1 e by
    rw [Metric.mem_ball,Real.dist_eq];exact abs_lt.mpr ⟨by linarith,by linarith⟩))
  refine ⟨_,y,a,selfCell cl i,⟨u.le.trans a.le,b.1.le,l.le,r.le⟩,?_⟩
  intro j
  by_cases ne : i=j
  · rw [ne]
  · have h' := hh j
    dsimp [S] at h'
    rw [if_neg ne] at h'
    exact le_of_lt h'
theorem proper {c : Config} (cl : Clean c 11) (l : Life c) (i : Idx) :
    l.start i < l.stop i := by
  have k := thinEnds cl l (someWide cl i)
  have g := cl.int i i.isLt
  exact lt_trans (k.1 g.2.2.1) (k.2 g.2.2.2)
#print axioms proper
end Square11.Geometry

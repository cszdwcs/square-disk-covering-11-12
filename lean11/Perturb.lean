import Generic
namespace Square11.Geometry
set_option maxHeartbeats 1500000

theorem perturb (c : Config) (hq : ∀ i, Q (c i)) {e : ℝ} (he : 0 < e)
    (n : ℕ) (hn : n ≤ 11) :
    ∃ b : Config, Clean b n ∧ ∀ i, |(b i).1-(c i).1| < e ∧ |(b i).2-(c i).2| < e := by
  induction n with
  | zero =>
    refine ⟨c, ?_, fun i => by simpa using he⟩
    constructor <;> intros <;> omega
  | succ n ih =>
    obtain ⟨b,cl,small⟩ := ih (by omega)
    let u : Idx := ⟨n,hn⟩
    obtain ⟨z,hz,zx,zy,cp,ct,cm,cf⟩ := fresh b (c u) (hq u) e he
    let f : Config := Function.update b u z
    have hu : f u = z := by simp [f]
    have old (i : Idx) (l : i.val < n) : f i = b i := by
      have t : i ≠ u := by intro m; subst i; exact lt_irrefl n l
      simp [f,t]
    refine ⟨f,?_,?_⟩
    · constructor
      · intro i hi
        by_cases eq : i=u
        · rw [eq,hu];exact hz
        · have v : i.val < n := by have nv : i.val ≠ n := fun e => eq (Fin.ext e); omega
          rw [old i v];exact cl.int i v
      · intro i j hij hj
        change i.val < j.val at hij
        rw [old i (by omega)]
        by_cases eq : j=u
        · rw [eq,hu];exact ⟨(cp i).1,(cp i).2,cm i⟩
        · have v : j.val < n := by have nv : j.val ≠ n := fun e => eq (Fin.ext e); omega
          rw [old j v];exact cl.pair i j hij v
      · intro i j k hij hjk hk
        change i.val < j.val at hij
        change j.val < k.val at hjk
        have hj : j.val < n := by omega
        rw [old i (by omega),old j hj]
        by_cases eq : k=u
        · rw [eq,hu]
          obtain ⟨dx,dy,_⟩ := cl.pair i j hij hj

          exact ⟨ct i j dx,fun p hp t => cf i j i p ⟨dx,dy,t,Or.inl hp⟩⟩
        · have v : k.val < n := by have nv : k.val ≠ n := fun e => eq (Fin.ext e); omega
          rw [old k v];exact cl.tri i j k hij hjk v
      · intro i j k l hij hjk hkl hl
        change i.val < j.val at hij
        change j.val < k.val at hjk
        change k.val < l.val at hkl
        have hk : k.val < n := by omega
        rw [old i (by omega),old j (by omega),old k hk]
        by_cases eq : l=u
        · rw [eq,hu]
          obtain ⟨dx,dy,_⟩ := cl.pair i j hij (by omega)
          have h := (cl.tri i j k hij hjk hk).1
          exact fun p t v => cf i j k p ⟨dx,dy,t,Or.inr ⟨h,v⟩⟩
        · have v : l.val < n := by have nv : l.val ≠ n := fun e => eq (Fin.ext e); omega
          rw [old l v];exact cl.four i j k l hij hjk hkl v
    · intro i
      by_cases eq : i=u
      · rw [eq,hu];exact ⟨zx,zy⟩
      · simpa [f,eq] using small i

noncomputable def clip1 (x : ℝ) := max 0 (min 1 x)
noncomputable def clip (c : Config) : Config := fun i => (clip1 (c i).1,clip1 (c i).2)
theorem clipQ (c : Config) (i : Idx) : Q (clip c i) := by
  simp [clip,clip1,Q]
theorem proj1 (x p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) : (p-clip1 x)^2 ≤ (p-x)^2 := by
  unfold clip1
  rcases le_total x 0 with h|h
  · rw [min_eq_right (by linarith : x ≤ 1),max_eq_left h]; nlinarith
  rcases le_total x 1 with e|e
  · rw [min_eq_right e,max_eq_right h]
  · rw [min_eq_left e,max_eq_right (by norm_num : (0:ℝ)≤1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr hq)]
theorem proj (c : Config) (i : Idx) (p : Pt) (hp : Q p) : D p (clip c i) ≤ D p (c i) :=
  add_le_add (proj1 _ _ hp.1 hp.2.1) (proj1 _ _ hp.2.2.1 hp.2.2.2)

theorem diff1 {x y p e : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (h : |x-y| < e) : (p-x)^2 < 2*e+(p-y)^2 := by
  obtain ⟨hl,hr⟩ := abs_lt.mp h
  by_cases k : 0 ≤ x+y-2*p
  · nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) k]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hl.le) (neg_nonneg.mpr (le_of_not_ge k))]

theorem cleanCover (c : Config) (r s : ℝ) (hc : Cover c r) (h : r < s) (hs : s < 1/4) :
    ∃ b : Config, Clean b 11 ∧ Cover b s ∧
       ∀ i p, Q p → D p (b i) ≤ (s-r)^2+2*(s-r)*2+D p (c i) := by
  have he : 0 < (s^2-r^2)/4 := by nlinarith [hc.1]
  obtain ⟨b,cl,near⟩ := perturb (clip c) (clipQ c) he 11 le_rfl
  have close (i : Idx) (p : Pt) (q : Q p) : D p (b i) ≤ s^2-r^2+D p (c i) := by
    obtain ⟨x,X,y,Y⟩ := cl.int i i.isLt
    obtain ⟨a,A,b',B⟩ := clipQ c i
    have d := diff1 x.le X.le a A q.1 q.2.1 (near i).1
    have g := diff1 y.le Y.le b' B q.2.2.1 q.2.2.2 (near i).2
    have w := proj c i p q
    unfold D at *
    linarith only [d,g,w]
  refine ⟨b,cl,⟨le_trans hc.1 h.le,?_⟩,?_⟩
  · intro p q
    obtain ⟨i,v⟩ := hc.2 p q
    exact ⟨i,by linarith [close i p q]⟩
  · intro i p q
    nlinarith [close i p q, mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 2-r by linarith)]
#print axioms cleanCover
end Square11.Geometry

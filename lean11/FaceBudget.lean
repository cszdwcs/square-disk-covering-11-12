import Surface
import Patterns
namespace Square11.Geometry.Scan
open Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {g : Diagram} {n : ℕ} {i j : Idx}
theorem used (q : SweepRun g n) (i : Idx) : ∃ a ≤ n, i ∈ (q.st a).live := by
  have first (k) (hk : k≤n) (m : i ∈ (q.st k).b) : ∃ a ≤ k, i ∈ (q.st a).live := by
    induction k with
    | zero => exact ⟨0,le_rfl,Finset.mem_sdiff.mpr ⟨m,by rw [q.init];simp⟩⟩
    | succ k ih =>
      by_cases h : i ∈ (q.st k).b
      · obtain ⟨a,l,w⟩ := ih (by omega) h;exact ⟨a,by omega,w⟩
      · have aux (s t : St) (e : Move g s t) (old : i ∉ s.b) (y : i ∈ t.b) : i ∈ t.live := by
          cases e with
          | enter a b f =>
            have u := (Finset.mem_insert.mp y).resolve_right old
            subst i;exact Finset.mem_sdiff.mpr ⟨y,b⟩
          | leave a b f => exact (old y).elim
        exact ⟨_,le_rfl,aux _ _ (q.step k hk) h m⟩
  exact first n le_rfl (by rw [q.done];simp)

theorem neighbor (h : Legal g) (q : SweepRun g n) (i : Idx) :
    ∃ a b, g.lt a b ∧ (i=a ∨ i=b) ∧ ∃ k ≤ n, J g (q.st k).live a b := by
  obtain ⟨k,kn,m⟩ := used q i
  obtain ⟨l,hl⟩ := pred (order h) m
  obtain ⟨r,hr⟩ := succ (order h) m
  cases l with
  | inl u => exact ⟨u,i,hl.2.2.1,Or.inr rfl,k,kn,hl⟩
  | inr u =>
    cases r with
    | inl v => exact ⟨i,v,hr.2.2.1,Or.inl rfl,k,kn,hr⟩
    | inr v =>
      have e : u=0 := hl.1
      have d : v=2 := hr.1
      subst u;subst v
      exact False.elim (oppH h i (sym h ((q.bar k).2 _ _ hl).1) ((q.bar k).2 _ _ hr).1)

def onRim (i : Idx) (f : Frame g) :=
  i ∈ f.left ∨ i ∈ f.base ∨ i ∈ f.right ∨ i ∈ f.top

theorem noLabel {a b : Idx} {l : List Idx} (h : i=a ∨ i=b) (m : i ∉ l) :
    lineCount a b l=0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y t =>
      have u : i ≠ x := fun e => m (by simp [e])
      have v : i ≠ y := fun e => m (by simp [e])
      have e : onEdge a b x y = 0 := by
        have z : ¬PairAt a b x y := by unfold PairAt;grind
        exact if_neg z
      unfold lineCount
      rw [stepsC]
      change onEdge a b x y + lineCount a b (y::t) = 0
      rw [e,ih (fun k => m (List.mem_cons_of_mem _ k)),zero_add]

theorem everySite {q : SweepRun g n} {f : Frame g} (h : Legal g) (t : Routed q f)
    (E : Fin n → Event) (ap : ∀ i : Fin n, Applies g (q.st i.val) (q.st (i.val+1)) (E i))
    (i : Idx) : onRim i f ∨ ∃ k ∈ Internal E, Appears (E k) i := by
  obtain ⟨a,b,l,e,m⟩ := neighbor h q i
  have p := edgeCount h t E ap l
  rw [show count (∃ k ≤ n, J g (q.st k).live a b) = 1 from if_pos m] at p
  by_contra! bad
  have u := bad.1
  unfold onRim at u
  push_neg at u
  have d : rimCount a b f = 0 := by
    unfold rimCount
    rw [noLabel e u.1,noLabel e u.2.1,noLabel e u.2.2.1,noLabel e u.2.2.2]
  have v : (∑ k,fee a b (E k))=0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases mm : middle (E k)
    · have r := bad.2 k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,mm⟩)
      have nt : ¬Includes (E k) a b := by rcases e with rfl|rfl <;> unfold Includes <;> tauto
      simp [fee,mm,←matched (order h) (ap k) mm l,count,nt]
    · exact if_neg mm
  omega

structure SurfaceData (g : Diagram) (n : ℕ) (E : Fin n → Event) (f : Frame g) : Prop where
  size : (Internal E).card + budget f = 24
  allSites : ∀ i, onRim i f ∨ ∃ k ∈ Internal E, Appears (E k) i
  triangles : ∀ k ∈ Internal E, g.face (E k).x (site (E k).i) (E k).y ∧
    Between g (E k).x (E k).y (E k).i
  degree : ∀ a b, a ≠ b →
     (rimCount a b f + useCount E (Internal E) a b = 0 ∨
      rimCount a b f + useCount E (Internal E) a b = 2)
  loose : ∀ T ⊆ Internal E, T.Nonempty → ∃ a b, a ≠ b ∧ useCount E T a b = 1

theorem reduceSurface (h : Legal g) : ∃ f : Frame g, (∃ r ∈ patterns, ∃ d, ∃ σ : Idx ≃ Idx,
    frameRow f = rename σ (oriented d r)) ∧ ∃ n ≤ 22, ∃ E : Fin n → Event, SurfaceData g n E f := by
  obtain ⟨n,m,⟨q⟩⟩ := timed h
  obtain ⟨f,t⟩ := routed h q
  obtain ⟨σ,c,d⟩ := encode h f
  obtain ⟨l,r,k⟩ := codeFilter h d
  have mem : ((c.left,c.right),(c.base,c.top)) ∈ seeds :=
    List.mem_filter.mpr ⟨tested _ _ l r k,compatible t.1 d⟩
  obtain ⟨rows,w,dir,π,e⟩ := checkedRows goodPatterns mem
  obtain ⟨E,ap⟩ := stepsExist h q.toRun
  refine ⟨f,⟨rows,w,dir,π.trans σ,?_⟩,n,m,E,budgetCount h t E ap,everySite h t E ap,
    fun i _ => ⟨(ap i).face,(ap i).order⟩,fun a b ne => ecount h t E ap ne,exposed h E ap⟩
  have aux : frameRow f = rename σ (seedRow ((c.left,c.right),(c.base,c.top))) := by
    unfold frameRow
    rw [d.1,d.2.1,d.2.2.1,d.2.2.2]
    rfl
  rw [aux,←e]
  simp [rename,List.map_map,Function.comp_def]
#print axioms reduceSurface
end
end Square11.Geometry.Scan

import Ends
namespace Square11.Geometry.Scan
set_option maxHeartbeats 2200000
variable {g : Diagram} {n m : ℕ} {s t : St} {i j k : Idx} {S : State} {w : Fin 4}
abbrev Face (g : Diagram) (w : Fin 4) (i j : Idx) := g.face (site i) (site j) (wall w)
theorem swapFace (h : Legal g) (f : Face g w i j) : Face g w j i := swap h f
theorem hitLeft (h : Legal g) (m : k ∉ S) (f : FlipFace g (insert k S) k)
    (a : L g S i) (b : L g (insert k S) j) : i=j ∨ Face g 0 i j := by
  by_cases e : i=j
  · exact Or.inl e
  obtain ⟨eq,adj⟩ := pushLeft (order h) e a b
  subst k
  exact Or.inr (rev h (f _ _ b adj))
theorem hitRight (h : Legal g) (m : k ∉ S) (f : FlipFace g (insert k S) k)
    (a : R g S i) (b : R g (insert k S) j) : i=j ∨ Face g 2 i j := by
  by_cases e : i=j
  · exact Or.inl e
  obtain ⟨eq,adj⟩ := pushRight (order h) e a b
  subst k
  exact Or.inr (f _ _ adj b)
theorem moveSide (h : Legal g) (mv : Move g s t) :
    (∀ i j, L g s.live i → L g t.live j → i=j ∨ Face g 0 i j) ∧
    (∀ i j, R g s.live i → R g t.live j → i=j ∨ Face g 2 i j) := by
  cases mv with
  | @enter b d k m z f =>
    have eq : insert k b \ d = insert k (b \ d) := by
      ext i; simp only [Finset.mem_sdiff,Finset.mem_insert]
      by_cases e : i=k
      · subst i;simp [z]
      · simp [e]
    simp only [St.live,eq] at f ⊢
    have no : k ∉ b \ d := by simp [m]
    exact ⟨fun _ _ => hitLeft h no f,fun _ _ => hitRight h no f⟩
  | @leave b d k m z f =>
    have eq : b \ d = insert k (b \ insert k d) := by
      ext i; simp only [Finset.mem_sdiff,Finset.mem_insert]
      by_cases e : i=k
      · subst i;simp [m,z]
      · simp [e]
    simp only [St.live] at f ⊢
    rw [eq] at f ⊢
    have no : k ∉ b \ insert k d := by simp
    exact ⟨fun _ _ a b => Or.imp Eq.symm (swapFace h) (hitLeft h no f b a),
           fun _ _ a b => Or.imp Eq.symm (swapFace h) (hitRight h no f b a)⟩

inductive Chain (g : Diagram) (w : Fin 4) : Idx → Idx → List Idx → Prop
| one (i : Idx) : Chain g w i i [i]
| cons {i j k l} : i ∉ l → Face g w i j → Chain g w j k l → Chain g w i k (i::l)

theorem chain_mem {l} (h : Chain g w i j l) : i ∈ l ∧ j ∈ l ∧ l.Nodup := by
  induction h with
  | one => simp
  | cons m _ _ ih => exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ ih.2.1,
      List.nodup_cons.mpr ⟨m,ih.2.2⟩⟩

theorem buildSide {f : ℕ → Idx} (step : ∀ t<n, f t=f (t+1) ∨ Face g w (f t) (f (t+1)))
    (interval : ∀ a t b, a≤t → t≤b → f a=f b → f a=f t)
    (m : ℕ) (h : m≤n) :
    ∃ l, Chain g w (f m) (f n) l ∧ (∀ i, i ∈ l ↔ ∃ t, m≤t ∧ t≤n ∧ f t=i) := by
  induction h using Nat.decreasingInduction with
  | self =>
    refine ⟨[f n],.one _,?_⟩
    intro i
    simp only [List.mem_singleton]
    constructor
    · intro e; exact ⟨n,le_rfl,le_rfl,e.symm⟩
    · rintro ⟨t,l,r,e⟩; rw [←le_antisymm l r] at e; exact e.symm
  | of_succ a ha ih =>
    obtain ⟨l,c,t⟩ := ih
    rcases step a ha with eq|neq
    · refine ⟨l,by rw [eq];exact c,?_⟩
      intro i;rw [t]
      constructor
      · rintro ⟨k,u,v,z⟩;exact ⟨k,by omega,v,z⟩
      · rintro ⟨k,u,v,z⟩
        rcases u.eq_or_lt with eqk|b
        · rw [←eqk] at z;exact ⟨_,le_rfl,ha,eq.symm.trans z⟩
        · exact ⟨k,b,v,z⟩
    · by_cases e : f a=f (a+1)
      · refine ⟨l,by rw [e];exact c,?_⟩
        intro i;rw [t]
        constructor
        · rintro ⟨k,u,v,z⟩;exact ⟨k,by omega,v,z⟩
        · rintro ⟨k,u,v,z⟩
          by_cases b : k=a
          · subst k;exact ⟨_,le_rfl,ha,e.symm.trans z⟩
          · exact ⟨k,by omega,v,z⟩
      have no : f a ∉ l := by
        intro mm
        obtain ⟨k,u,v,z⟩ := (t _).mp mm
        exact e (interval a (a+1) k (by omega) u z.symm)
      refine ⟨_,Chain.cons no neq c,?_⟩
      intro i
      rw [List.mem_cons,t]
      constructor
      · rintro (z|⟨k,u,v,z⟩)
        · exact ⟨a,le_rfl,ha.le,z.symm⟩
        · exact ⟨k,by omega,v,z⟩
      · rintro ⟨k,u,v,z⟩
        by_cases b : k=a
        · subst k; exact Or.inl z.symm
        · exact Or.inr ⟨k,by omega,v,z⟩
end Square11.Geometry.Scan

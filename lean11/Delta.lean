import Initial
namespace Square11.Geometry.Scan
variable {g : Diagram} {i j k : Idx} {a b c d : Vtx} {S : State}
set_option maxHeartbeats 2000000
theorem prevUniq (o : Order g) (a₁ : Edge g S a (site i))
    (a₂ : Edge g S b (site i)) : a=b := by
  cases a with
  | inl j =>
    cases b with
    | inl k =>
      by_cases e : j=k
      · rw [e]
      exact False.elim ((o.total j k e).elim
        (fun v => a₁.2.2.2 _ a₂.1 v a₂.2.2.1) (fun v => a₂.2.2.2 _ a₁.1 v a₁.2.2.1))
    | inr k => exact False.elim (a₂.2.2 j a₁.1 a₁.2.2.1)
  | inr j =>
    cases b with
    | inl k => exact False.elim (a₁.2.2 k a₂.1 a₂.2.2.1)
    | inr k => exact congrArg Sum.inr (a₁.1.trans a₂.1.symm)
theorem nextUniq (o : Order g) (a₁ : Edge g S (site i) a)
    (a₂ : Edge g S (site i) b) : a=b := by
  cases a with
  | inl j =>
    cases b with
    | inl k =>
      by_cases e : j=k
      · rw [e]
      exact False.elim ((o.total j k e).elim
        (fun v => a₂.2.2.2 _ a₁.2.1 a₁.2.2.1 v) (fun v => a₁.2.2.2 _ a₂.2.1 a₂.2.2.1 v))
    | inr k => exact False.elim (a₂.2.2 j a₁.2.1 a₁.2.2.1)
  | inr j =>
    cases b with
    | inl k => exact False.elim (a₁.2.2 k a₂.2.1 a₂.2.2.1)
    | inr k => exact congrArg Sum.inr (a₁.1.trans a₂.1.symm)

theorem strictlyBetween (x : Edge g S a (site i)) (y : Edge g S (site i) b) :
    Between g a b i := by
  constructor
  · cases a
    · exact x.2.2.1
    · exact x.1
  · cases b
    · exact y.2.2.1
    · exact y.1

theorem removeEnds (e : HasEnds (insert i S) a) (h : a ≠ site i) : HasEnds S a := by
  cases a with
  | inl j => exact (Finset.mem_insert.mp e).resolve_left (fun p => h (congrArg Sum.inl p))
  | inr _ => trivial

theorem merged (o : Order g) (ns : S.Nonempty) (ni : i ∉ S)
    (x : Edge g (insert i S) a (site i)) (y : Edge g (insert i S) (site i) b) :
    Edge g S a b := by
  have m := strictlyBetween x y
  have gap (k) (h : k ∈ S) (u : West g.lt a k) (v : East g.lt k b) : False := by
    rcases o.total k i (fun e => ni (e ▸ h)) with l|l
    · exact clear x ⟨u,l⟩ (Finset.mem_insert_of_mem h)
    · exact clear y ⟨l,v⟩ (Finset.mem_insert_of_mem h)
  have aa := removeEnds (leftEnd x) (by rintro rfl;exact o.ir _ m.1)
  have bb := removeEnds (rightEnd y) (by rintro rfl;exact o.ir _ m.2)
  cases a <;> cases b
  · exact ⟨aa,bb,o.trans _ _ _ x.2.2.1 y.2.2.1,gap⟩
  · exact ⟨y.1,aa,fun k h l => gap k h l y.1⟩
  · exact ⟨x.1,bb,fun k h l => gap k h x.1 l⟩
  · obtain ⟨k,h⟩ := ns
    exact False.elim (gap k h x.1 y.1)

theorem splitEdges (o : Order g) (e : Edge g S a b) (m : Between g a b i) :
    Edge g (insert i S) a (site i) ∧ Edge g (insert i S) (site i) b := by
  have gl (k) (h : k ∈ insert i S) (u : West g.lt a k) (v : g.lt k i) : False := by
    have w : East g.lt k b := by
      cases b
      · exact o.trans _ _ _ v m.2
      · exact m.2
    exact clear e ⟨u,w⟩ ((Finset.mem_insert.mp h).resolve_left (o.ne v))
  have gr (k) (h : k ∈ insert i S) (u : g.lt i k) (v : East g.lt k b) : False := by
    have w : West g.lt a k := by
      cases a
      · exact o.trans _ _ _ m.1 u
      · exact m.1
    exact clear e ⟨w,v⟩ ((Finset.mem_insert.mp h).resolve_left (o.ne u).symm)
  constructor
  · have ha := leftEnd e
    cases a
    · exact ⟨Finset.mem_insert_of_mem ha,Finset.mem_insert_self _ _,m.1,gl⟩
    · exact ⟨m.1,Finset.mem_insert_self _ _,fun k h v => gl k h m.1 v⟩
  · have hb := rightEnd e
    cases b
    · exact ⟨Finset.mem_insert_self _ _,Finset.mem_insert_of_mem hb,m.2,gr⟩
    · exact ⟨m.2,Finset.mem_insert_self _ _,fun k h u => gr k h u m.2⟩

def Diff (P Q : Prop) := (P ∧ ¬Q) ∨ (Q ∧ ¬P)
def Changed (a : Vtx) (i : Idx) (b c d : Vtx) :=
  (c=a ∧ d=b) ∨ (c=a ∧ d=site i) ∨ (c=site i ∧ d=b)
theorem delta (o : Order g) (ns : S.Nonempty) (ni : i ∉ S)
    (x : Edge g (insert i S) a (site i)) (y : Edge g (insert i S) (site i) b) :
    Diff (Edge g S c d) (Edge g (insert i S) c d) ↔ Changed a i b c d := by
  constructor
  · rintro (⟨u,v⟩|⟨u,v⟩)
    · have m : Between g c d i := by
        by_contra n
        apply v
        have hu (a) (h : HasEnds S a) : HasEnds (insert i S) a := by
          cases a
          · exact Finset.mem_insert_of_mem h
          · trivial
        refine rebuild u (hu _ (leftEnd u)) (hu _ (rightEnd u)) ?_
        intro k h
        rcases Finset.mem_insert.mp h with rfl|e
        · exact n
        · exact fun z => clear u z e
      obtain ⟨l,r⟩ := splitEdges o u m
      exact Or.inl ⟨prevUniq o l x,nextUniq o r y⟩
    · by_cases h : c=site i
      · subst c; exact Or.inr (Or.inr ⟨rfl,nextUniq o u y⟩)
      by_cases k : d=site i
      · subst d; exact Or.inr (Or.inl ⟨prevUniq o u x,rfl⟩)
      exact False.elim (v (rebuild u (removeEnds (leftEnd u) h) (removeEnds (rightEnd u) k)
        (fun _ m t => clear u t (Finset.mem_insert_of_mem m))))
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact Or.inl ⟨merged o ns ni x y,fun q => clear q (strictlyBetween x y) (Finset.mem_insert_self _ _)⟩
    · exact Or.inr ⟨x,fun q => ni (rightEnd q)⟩
    · exact Or.inr ⟨y,fun q => ni (leftEnd q)⟩
#print axioms delta
end Square11.Geometry.Scan

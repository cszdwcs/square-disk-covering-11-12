import Timeline
namespace Square11.Geometry.Scan
set_option maxHeartbeats 1400000
variable {g : Diagram} {a b c i j k : Idx} {x y z : Vtx} {S : State}

theorem least (o : Order g) (S : State) (h : S.Nonempty) :
    ∃ i ∈ S, ∀ j ∈ S, ¬g.lt j i := by
  induction S using Finset.induction_on with
  | empty => simp at h
  | @insert a S ha ih =>
    by_cases n : S.Nonempty
    · obtain ⟨i,hi,m⟩ := ih n
      by_cases u : g.lt a i
      · refine ⟨a,Finset.mem_insert_self _ _,?_⟩
        intro j hj v
        rcases Finset.mem_insert.mp hj with rfl|e
        · exact o.ir _ v
        · exact m j e (o.trans _ _ _ v u)
      · refine ⟨i,Finset.mem_insert_of_mem hi,?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|e
        · exact u
        · exact m j e
    · rw [Finset.not_nonempty_iff_eq_empty.mp n]
      exact ⟨a,by simp,by simp [o.ir]⟩

def mirrorOrd (g : Diagram) : Diagram := {g with lt := fun i j => g.lt j i}
theorem revOrd (o : Order g) : Order (mirrorOrd g) :=
 ⟨o.ir,fun i j ne => o.total j i ne.symm,fun _ _ _ a b => o.trans _ _ _ b a⟩

abbrev L (g : Diagram) (S : State) (i : Idx) := Edge g S (wall 0) (site i)
abbrev R (g : Diagram) (S : State) (i : Idx) := Edge g S (site i) (wall 2)
abbrev J (g : Diagram) (S : State) (i j : Idx) := Edge g S (site i) (site j)
theorem endpoints (o : Order g) (h : S.Nonempty) :
    (∃ i, L g S i) ∧ (∃ i, R g S i) := by
  obtain ⟨a,ha⟩ := least o S h
  obtain ⟨b,hb⟩ := least (revOrd o) S h
  exact ⟨⟨a,rfl,ha⟩,⟨b,rfl,hb⟩⟩
theorem uniqueL (o : Order g) (a : L g S i) (b : L g S j) : i=j := by
  by_contra n
  exact (o.total i j n).elim (b.2.2 _ a.2.1) (a.2.2 _ b.2.1)
theorem uniqueR (o : Order g) (a : R g S i) (b : R g S j) : i=j := by
  by_contra n
  exact (o.total i j n).elim (a.2.2 _ b.2.1) (b.2.2 _ a.2.1)
theorem pred (o : Order g) (m : i ∈ S) :
    ∃ u : Vtx, Edge g S u (site i) := by
  classical
  let F := S.filter fun j => g.lt j i
  by_cases h : F.Nonempty
  · obtain ⟨j,u,v⟩ := least (revOrd o) F h
    obtain ⟨a,b⟩ := Finset.mem_filter.mp u
    exact ⟨site j,a,m,b,fun k hk l r => v k (Finset.mem_filter.mpr ⟨hk,r⟩) l⟩
  · exact ⟨wall 0,rfl,m,fun j hj t => h ⟨j,Finset.mem_filter.mpr ⟨hj,t⟩⟩⟩
theorem succ (o : Order g) (m : i ∈ S) :
    ∃ u : Vtx, Edge g S (site i) u := by
  classical
  let F := S.filter fun j => g.lt i j
  by_cases h : F.Nonempty
  · obtain ⟨j,u,v⟩ := least o F h
    obtain ⟨a,b⟩ := Finset.mem_filter.mp u
    exact ⟨site j,m,a,b,fun k hk l r => v k (Finset.mem_filter.mpr ⟨hk,l⟩) r⟩
  · exact ⟨wall 2,rfl,m,fun j hj t => h ⟨j,Finset.mem_filter.mpr ⟨hj,t⟩⟩⟩

theorem facesym (h : Legal g) (f : g.face x y z) :
    g.face y x z ∧ g.face y z x := h.2.2.2.2.2.2.1 _ _ _ f
theorem turn (h : Legal g) (f : g.face x y z) : g.face y z x := (facesym h f).2
theorem swap (h : Legal g) (f : g.face x y z) : g.face y x z := (facesym h f).1
theorem rev (h : Legal g) (f : g.face x y z) : g.face z y x := swap h (turn h f)
theorem pushLeft (o : Order g) (ne : i ≠ j)
    (a : L g S i) (b : L g (insert k S) j) :
    j=k ∧ J g (insert k S) j i := by
  have N : j ∉ S := fun t => ne (uniqueL o a ⟨rfl,t,fun x hx => b.2.2 _ (Finset.mem_insert_of_mem hx)⟩)
  have e := (Finset.mem_insert.mp b.2.1).resolve_right N
  subst k
  refine ⟨rfl,b.2.1,Finset.mem_insert_of_mem a.2.1,
    (o.total _ _ ne.symm).resolve_right (b.2.2 i (Finset.mem_insert_of_mem a.2.1)),?_⟩
  intro x hx m n
  rcases Finset.mem_insert.mp hx with rfl|t
  · exact o.ir _ m
  · exact a.2.2 x t n
theorem pushRight (o : Order g) (ne : i ≠ j)
    (a : R g S i) (b : R g (insert k S) j) :
    j=k ∧ J g (insert k S) i j := by
  have N : j ∉ S := fun t => ne (uniqueR o a ⟨rfl,t,fun x hx => b.2.2 _ (Finset.mem_insert_of_mem hx)⟩)
  have e := (Finset.mem_insert.mp b.2.1).resolve_right N
  subst k
  refine ⟨rfl,Finset.mem_insert_of_mem a.2.1,b.2.1,
    (o.total _ _ ne).resolve_right (b.2.2 i (Finset.mem_insert_of_mem a.2.1)),?_⟩
  intro x hx m n
  rcases Finset.mem_insert.mp hx with rfl|t
  · exact o.ir _ n
  · exact a.2.2 x t m
end Square11.Geometry.Scan

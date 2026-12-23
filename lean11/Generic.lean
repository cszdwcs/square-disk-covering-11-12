import Geometry
namespace Square11.Geometry
set_option maxHeartbeats 1200000

def inside (p : Pt) := 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1
structure Clean (b : Config) (n : ℕ) : Prop where
  int : ∀ i, i.val < n → inside (b i)
  pair : ∀ i j : Idx, i < j → j.val < n →
    (b i).1 ≠ (b j).1 ∧ (b i).2 ≠ (b j).2 ∧ ∀ t, D (mark t) (b i) ≠ D (mark t) (b j)
  tri : ∀ i j k : Idx, i < j → j < k → k.val < n →
    det (b i) (b j) (b k) ≠ 0 ∧
    ∀ p, boundary p → D p (b i) = D p (b j) → D p (b i) ≠ D p (b k)
  four : ∀ i j k l : Idx, i < j → j < k → k < l → l.val < n →
    ∀ p, D p (b i) = D p (b j) → D p (b i) = D p (b k) → D p (b i) ≠ D p (b l)

def extra (c : Config) (i j k : Idx) : Set Pt :=
  {p | (c i).1 ≠ (c j).1 ∧ (c i).2 ≠ (c j).2 ∧ D p (c i)=D p (c j) ∧
    (boundary p ∨ (det (c i) (c j) (c k) ≠ 0 ∧ D p (c i)=D p (c k)))}
theorem finiteExtra (c : Config) (i j k : Idx) : (extra c i j k).Finite := by
  classical
  by_cases he : (extra c i j k).Nonempty
  · obtain ⟨p,hx,hy,_⟩ := he
    have a := (edge_unique hx hy 0).union (edge_unique hx hy 1)
    have b : {p | det (c i) (c j) (c k) ≠ 0 ∧ D p (c i)=D p (c j) ∧ D p (c i)=D p (c k)}.Finite := by
      apply Set.Subsingleton.finite
      rintro p ⟨h,u,v⟩ q ⟨_,s,t⟩
      exact triple_unique h (show p ∈ _ from ⟨u,v⟩) (show q ∈ _ from ⟨s,t⟩)
    apply (a.union b).subset
    rintro p ⟨_,_,u,h|⟨d,t⟩⟩
    · left
      rcases h with h|h|h|h
      · exact Or.inl ⟨u,Or.inl h⟩
      · exact Or.inr ⟨u,Or.inl h⟩
      · exact Or.inl ⟨u,Or.inr h⟩
      · exact Or.inr ⟨u,Or.inr h⟩
    · exact Or.inr ⟨d,u,t⟩
  · exact Set.finite_empty.subset (fun p hp => (he ⟨p,hp⟩).elim)
theorem fresh (c : Config) (p : Pt) (hq : Q p) (e : ℝ) (he : 0 < e) :
    ∃ z : Pt, inside z ∧ |z.1-p.1|<e ∧ |z.2-p.2|<e ∧
      (∀ i, (c i).1 ≠ z.1 ∧ (c i).2 ≠ z.2) ∧
      (∀ i j, (c i).1 ≠ (c j).1 → det (c i) (c j) z ≠ 0) ∧
      (∀ i t, D (mark t) (c i) ≠ D (mark t) z) ∧
      ∀ i j k, ∀ q ∈ extra c i j k, D q (c i) ≠ D q z := by
  classical
  obtain ⟨x,hx,hx',cx,f⟩ := near (Set.finite_range (fun i => (c i).1)) hq.1 hq.2.1 he
  have lines (i j : Idx) :
      {y : ℝ | (c i).1 ≠ (c j).1 ∧ det (c i) (c j) (x,y)=0}.Finite := by
    by_cases t : (c i).1 ≠ (c j).1
    · exact (badLine x t).subset (fun _ h => h.2)
    · simp [t]
  have k1 := Set.finite_iUnion (fun i => Set.finite_iUnion (lines i))
  have k2 := Set.finite_iUnion (fun i => Set.finite_iUnion (fun t =>
    circle_finite x (mark t) (D (mark t) (c i))))
  have k3 := Set.finite_iUnion (fun i => Set.finite_iUnion (fun j => Set.finite_iUnion (fun k =>
    (finiteExtra c i j k).biUnion (fun q _ => circle_finite x q (D q (c i))))))
  obtain ⟨y,hy,hy',cy,g⟩ := near
    ((((Set.finite_range (fun i => (c i).2)).union k1).union k2).union k3) hq.2.2.1 hq.2.2.2 he
  simp only [Set.mem_union,not_or,Set.mem_iUnion,not_exists] at g
  exact ⟨(x,y),⟨hx,hx',hy,hy'⟩,cx,cy,
    fun i => ⟨fun h => f ⟨i,h⟩,fun h => g.1.1.1 ⟨i,h⟩⟩,
    fun i j h d => g.1.1.2 i j ⟨h,d⟩,
    fun i t h => g.1.2 i t h.symm,
    fun i j k q m h => g.2 i j k q m h.symm⟩
end Square11.Geometry

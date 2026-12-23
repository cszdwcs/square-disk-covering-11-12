import Incidence
namespace Square11.Geometry.Scan
variable {g : Diagram} {n : ℕ} {w : Fin 4}
set_option maxHeartbeats 2400000
def Paid (f : ℕ → Idx) (m n : ℕ) (l : List Idx) :=
  ∀ w : Idx → Idx → ℕ, (∀ i, w i i=0) →
    (∑ i ∈ Finset.range n, w (f i) (f (i+1))) =
      (∑ i ∈ Finset.range m, w (f i) (f (i+1))) +
       ((steps l).map (fun v => w v.1 v.2)).sum
theorem richSide {f : ℕ → Idx} (step : ∀ t<n, f t=f (t+1) ∨ Face g w (f t) (f (t+1)))
    (intv : ∀ a t b, a≤t → t≤b → f a=f b → f a=f t) (m : ℕ) (h : m≤n) :
    ∃ l, Chain g w (f m) (f n) l ∧ l.Pairwise (Happens f m n) ∧ Paid f m n l ∧
      (∀ i, i ∈ l ↔ ∃ t, m≤t ∧ t≤n ∧ f t=i) := by
  induction h using Nat.decreasingInduction with
  | self =>
    refine ⟨[f n],.one _,by simp,by intro w _;simp [steps],?_⟩
    intro i
    simp only [List.mem_singleton]
    constructor
    · intro e; exact ⟨n,le_rfl,le_rfl,e.symm⟩
    · rintro ⟨t,l,r,e⟩; rw [←le_antisymm l r] at e; exact e.symm
  | of_succ a ha ih =>
    obtain ⟨l,c,p,pay,t⟩ := ih
    have weaker : l.Pairwise (Happens f a n) := by
      apply p.imp
      rintro i j ⟨x,y,u,b,d,e,h⟩
      exact ⟨x,y,by omega,b,d,e,h⟩
    by_cases eq : f a=f (a+1)
    · refine ⟨l,by rw [eq];exact c,weaker,?_,?_⟩
      · intro w z
        have P := pay w z
        rw [Finset.sum_range_succ,eq,z,add_zero] at P
        exact P
      intro i;rw [t]
      constructor
      · rintro ⟨k,u,v,z⟩;exact ⟨k,by omega,v,z⟩
      · rintro ⟨k,u,v,z⟩
        by_cases b : k=a
        · subst k;exact ⟨_,le_rfl,ha,eq.symm.trans z⟩
        · exact ⟨k,by omega,v,z⟩
    have no : f a ∉ l := by
      intro mm
      obtain ⟨k,u,v,z⟩ := (t _).mp mm
      exact eq (intv a (a+1) k (by omega) u z.symm)
    refine ⟨_,Chain.cons no ((step a ha).resolve_left eq) c, List.pairwise_cons.mpr ⟨?_,weaker⟩,?_,?_⟩
    · intro i m
      obtain ⟨k,u,v,z⟩ := (t i).mp m
      exact ⟨a,k,le_rfl,u,v,rfl,z⟩
    · intro w z
      have P := pay w z
      obtain ⟨tail,ht⟩ := firstEl c
      rw [Finset.sum_range_succ] at P
      rw [stepsC,ht]
      rw [ht] at P
      simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero]
      exact P.trans (by simp [add_assoc])
    · intro i
      rw [List.mem_cons,t]
      constructor
      · rintro (z|⟨k,u,v,z⟩)
        · exact ⟨a,le_rfl,ha.le,z.symm⟩
        · exact ⟨k,by omega,v,z⟩
      · rintro ⟨k,u,v,z⟩
        by_cases b : k=a
        · subst k; exact Or.inl z.symm
        · exact Or.inr ⟨k,by omega,v,z⟩

def Routed (q : SweepRun g n) (f : Frame g) :=
  Chrono q f ∧
  (∃ x y : ℕ → Idx, (∀ t, L g (q.st t).live (x t)) ∧ (∀ t, R g (q.st t).live (y t)) ∧
      Paid x 0 n f.left ∧ Paid y 0 n f.right)
theorem routed (h : Legal g) (q : SweepRun g n) :
    ∃ f : Frame g, Routed q f := by
  have o := order h
  choose x hx using fun t => (endpoints o (q.bar t).1).1
  choose y hy using fun t => (endpoints o (q.bar t).1).2
  obtain ⟨b,cb,eb,pb⟩ := along (w:=1) o (hx 0) (hy 0)
    (fun i j e => q.bottom _ _ e)
  obtain ⟨t,ct,et,pt⟩ := along (w:=3) o (hx n) (hy n)
    (fun i j e => q.top _ _ e)
  obtain ⟨l,cl,ol,pl,el⟩ := richSide (w:=0) (f:=x)
    (fun t k => (moveSide h (q.step t k)).1 _ _ (hx t) (hx (t+1)))
    (fun a t b m r e => uniqueL o (q.edge m r (hx a) (by rw [e];exact hx b)) (hx t))
    0 (Nat.zero_le _)
  obtain ⟨r,cr,orr,pr,er⟩ := richSide (w:=2) (f:=y)
    (fun t k => (moveSide h (q.step t k)).2 _ _ (hy t) (hy (t+1)))
    (fun a t b m r e => uniqueR o (q.edge m r (hy a) (by rw [e];exact hy b)) (hy t))
    0 (Nat.zero_le _)
  refine ⟨⟨x 0,y 0,y n,x n,l,b,r,t,q.bottom _ _ (hx 0),q.bottom _ _ (hy 0),
      q.top _ _ (hy n),q.top _ _ (hx n),cl,cb,cr,ct,pb,pt⟩,⟨?_,?_,eb,et,?_,?_⟩,⟨x,y,hx,hy,pl,pr⟩⟩
  · apply ol.imp; rintro i j ⟨u,v,_,m,h,e,d⟩;subst i;subst j;exact ⟨u,v,m,h,hx u,hx v⟩
  · apply orr.imp; rintro i j ⟨u,v,_,m,h,e,d⟩;subst i;subst j;exact ⟨u,v,m,h,hy u,hy v⟩
  · intro i
    change (i ∈ l) ↔ _
    rw [el]
    constructor
    · rintro ⟨j,_,hj,rfl⟩; exact ⟨j,hj,hx j⟩
    · rintro ⟨j,hj,u⟩;exact ⟨j,Nat.zero_le _,hj,uniqueL o (hx j) u⟩
  · intro i
    change (i ∈ r) ↔ _
    rw [er]
    constructor
    · rintro ⟨j,_,hj,rfl⟩;exact ⟨j,hj,hy j⟩
    · rintro ⟨j,hj,u⟩;exact ⟨j,Nat.zero_le _,hj,uniqueR o (hy j) u⟩
#print axioms routed
end Square11.Geometry.Scan

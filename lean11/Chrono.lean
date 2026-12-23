import Seeds
namespace Square11.Geometry.Scan
variable {g : Diagram} {n : ℕ} {w : Fin 4}
set_option maxHeartbeats 1800000

def Earlier (q : Run g n) (e : Diagram → St → Idx → Prop) (i j : Idx) :=
  ∃ a b, a < b ∧ b ≤ n ∧ e g (q.st a) i ∧ e g (q.st b) j
def Happens (f : ℕ → Idx) (m n : ℕ) (i j : Idx) :=
  ∃ a b, m ≤ a ∧ a < b ∧ b ≤ n ∧ f a=i ∧ f b=j

theorem sideSeq {f : ℕ → Idx} (step : ∀ t<n, f t=f (t+1) ∨ Face g w (f t) (f (t+1)))
    (intv : ∀ a t b, a≤t → t≤b → f a=f b → f a=f t) (m : ℕ) (h : m≤n) :
    ∃ l, Chain g w (f m) (f n) l ∧ l.Pairwise (Happens f m n) ∧
      (∀ i, i ∈ l ↔ ∃ t, m≤t ∧ t≤n ∧ f t=i) := by
  induction h using Nat.decreasingInduction with
  | self =>
    refine ⟨[f n],.one _,by simp,?_⟩
    intro i
    simp only [List.mem_singleton]
    constructor
    · intro e; exact ⟨n,le_rfl,le_rfl,e.symm⟩
    · rintro ⟨t,l,r,e⟩; rw [←le_antisymm l r] at e; exact e.symm
  | of_succ a ha ih =>
    obtain ⟨l,c,p,t⟩ := ih
    have weaker : l.Pairwise (Happens f a n) := by
      apply p.imp
      rintro i j ⟨x,y,u,b,d,e,h⟩
      exact ⟨x,y,by omega,b,d,e,h⟩
    by_cases eq : f a=f (a+1)
    · refine ⟨l,by rw [eq];exact c,weaker,?_⟩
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
    refine ⟨_,Chain.cons no ((step a ha).resolve_left eq) c, List.pairwise_cons.mpr ⟨?_,weaker⟩,?_⟩
    · intro i m
      obtain ⟨k,u,v,z⟩ := (t i).mp m
      exact ⟨a,k,le_rfl,u,v,rfl,z⟩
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

def Chrono (q : SweepRun g n) (f : Frame g) :=
  f.left.Pairwise (Earlier q.toRun OccL) ∧ f.right.Pairwise (Earlier q.toRun OccR) ∧
  f.base.toFinset=(q.st 0).live ∧ f.top.toFinset=(q.st n).live ∧
  (∀ i, i ∈ f.left ↔ ∃ t ≤ n, OccL g (q.st t) i) ∧
  (∀ i, i ∈ f.right ↔ ∃ t ≤ n, OccR g (q.st t) i)

theorem chrono (h : Legal g) (q : SweepRun g n) :
    ∃ f : Frame g, Chrono q f := by
  have o := order h
  choose x hx using fun t => (endpoints o (q.bar t).1).1
  choose y hy using fun t => (endpoints o (q.bar t).1).2
  obtain ⟨b,cb,eb,pb⟩ := along (w:=1) o (hx 0) (hy 0)
    (fun i j e => q.bottom _ _ e)
  obtain ⟨t,ct,et,pt⟩ := along (w:=3) o (hx n) (hy n)
    (fun i j e => q.top _ _ e)
  obtain ⟨l,cl,ol,el⟩ := sideSeq (w:=0) (f:=x)
    (fun t k => (moveSide h (q.step t k)).1 _ _ (hx t) (hx (t+1)))
    (fun a t b m r e => uniqueL o (q.edge m r (hx a) (by rw [e];exact hx b)) (hx t))
    0 (Nat.zero_le _)
  obtain ⟨r,cr,orr,er⟩ := sideSeq (w:=2) (f:=y)
    (fun t k => (moveSide h (q.step t k)).2 _ _ (hy t) (hy (t+1)))
    (fun a t b m r e => uniqueR o (q.edge m r (hy a) (by rw [e];exact hy b)) (hy t))
    0 (Nat.zero_le _)
  refine ⟨⟨x 0,y 0,y n,x n,l,b,r,t,q.bottom _ _ (hx 0),q.bottom _ _ (hy 0),
      q.top _ _ (hy n),q.top _ _ (hx n),cl,cb,cr,ct,pb,pt⟩,?_,?_,eb,et,?_,?_⟩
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
#print axioms chrono
end Square11.Geometry.Scan

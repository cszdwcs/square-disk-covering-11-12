import Sides
namespace Square11.Geometry.Scan
set_option maxHeartbeats 1800000
variable {g : Diagram} {S : State} {w : Fin 4} {a b i j : Idx} {n : ℕ}

theorem along {S : State} (o : Order g) (la : L g S a) (rb : R g S b)
    (edges : ∀ i j, J g S i j → Face g w i j) :
    ∃ l, Chain g w a b l ∧ l.toFinset=S ∧ l.Pairwise g.lt := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    by_cases h : a=b
    · subst b
      refine ⟨[a],.one _,?_,by simp⟩
      ext i; simp
      constructor
      · rintro rfl;exact la.2.1
      · intro m
        by_contra t
        exact (o.total i a t).elim (la.2.2 i m) (rb.2.2 i m)
    let Q := S.erase a
    have bq : b ∈ Q := Finset.mem_erase.mpr ⟨Ne.symm h,rb.2.1⟩
    have q : Q ⊂ S := Finset.erase_ssubset la.2.1
    have r : R g Q b := ⟨rfl,bq,fun x hx => rb.2.2 _ (q.1 hx)⟩
    obtain ⟨j,v⟩ := (endpoints o (show Q.Nonempty from ⟨b,bq⟩)).1
    have eq : insert a Q = S := Finset.insert_erase la.2.1
    have f : J g S a j := by
      have k : L g (insert a Q) a := by rw [eq];exact la
      have w := (pushLeft o (Finset.mem_erase.mp v.2.1).1 v k).2
      rwa [eq] at w
    have sub : ∀ x y, J g Q x y → Face g w x y := by
      intro x y hxy
      apply edges
      refine ⟨q.1 hxy.1,q.1 hxy.2.1,hxy.2.2.1,?_⟩
      intro k mk l r
      exact hxy.2.2.2 k (Finset.mem_erase.mpr ⟨fun e => la.2.2 x (q.1 hxy.1) (e ▸ l),mk⟩) l r
    obtain ⟨l,hl,sl,pl⟩ := ih Q q v r sub
    have mem (x) (m : x ∈ l) : x ∈ Q := by rw [←sl];simpa
    refine ⟨a::l, .cons (fun m => (Finset.mem_erase.mp (mem a m)).1 rfl) (edges _ _ f) hl,?_,?_⟩
    · rw [List.toFinset_cons,sl,eq]
    · rw [List.pairwise_cons]
      exact ⟨fun x m => (o.total a x (Finset.mem_erase.mp (mem x m)).1.symm).resolve_right
        (la.2.2 _ (q.1 (mem x m))),pl⟩

structure Frame (g : Diagram) where
  A : Idx
  B : Idx
  C : Idx
  D : Idx
  left : List Idx
  base : List Idx
  right : List Idx
  top : List Idx
  ca : g.face (wall 0) (site A) (wall 1)
  cb : g.face (site B) (wall 2) (wall 1)
  cc : g.face (site C) (wall 2) (wall 3)
  cd : g.face (wall 0) (site D) (wall 3)
  l : Chain g 0 A D left
  d : Chain g 1 A B base
  r : Chain g 2 B C right
  t : Chain g 3 D C top
  hb : base.Pairwise g.lt
  ht : top.Pairwise g.lt

def Extracts (q : SweepRun g n) (f : Frame g) :=
  f.base.toFinset=(q.st 0).live ∧ f.top.toFinset=(q.st n).live ∧
  (∀ i, i ∈ f.left ↔ ∃ t ≤ n, OccL g (q.st t) i) ∧
  (∀ i, i ∈ f.right ↔ ∃ t ≤ n, OccR g (q.st t) i)

theorem frame (h : Legal g) (q : SweepRun g n) :
    ∃ f : Frame g, Extracts q f := by
  have o := order h
  choose x hx using fun t => (endpoints o (q.bar t).1).1
  choose y hy using fun t => (endpoints o (q.bar t).1).2
  obtain ⟨b,cb,eb,pb⟩ := along (w:=1) o (hx 0) (hy 0)
    (fun i j e => q.bottom _ _ e)
  obtain ⟨t,ct,et,pt⟩ := along (w:=3) o (hx n) (hy n)
    (fun i j e => q.top _ _ e)
  obtain ⟨l,cl,el⟩ := buildSide (w:=0) (f:=x)
    (fun t k => (moveSide h (q.step t k)).1 _ _ (hx t) (hx (t+1)))
    (fun a t b m r e => uniqueL o (q.edge m r (hx a) (by rw [e];exact hx b)) (hx t))
    0 (Nat.zero_le _)
  obtain ⟨r,cr,er⟩ := buildSide (w:=2) (f:=y)
    (fun t k => (moveSide h (q.step t k)).2 _ _ (hy t) (hy (t+1)))
    (fun a t b m r e => uniqueR o (q.edge m r (hy a) (by rw [e];exact hy b)) (hy t))
    0 (Nat.zero_le _)
  refine ⟨⟨x 0,y 0,y n,x n,l,b,r,t,q.bottom _ _ (hx 0),q.bottom _ _ (hy 0),
      q.top _ _ (hy n),q.top _ _ (hx n),cl,cb,cr,ct,pb,pt⟩,eb,et,?_,?_⟩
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
#print axioms frame
end Square11.Geometry.Scan

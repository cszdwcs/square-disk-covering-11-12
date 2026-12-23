import Names
import Mathlib.Data.Fintype.EquivFin
namespace Square11.Geometry.Scan
set_option maxHeartbeats 2400000
variable {g : Diagram} {f : Frame g} {a : Anchors f}

def Names.fn (s : Names a) (i : Idx) : Idx :=
  if h : i.val < 9 then a.loc ⟨i.val,h⟩ else if i.val=9 then s.x else s.y
theorem Names.bij (s : Names a) : Function.Bijective s.fn := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨?_,rfl⟩
  intro i
  rcases s.full i with h|h|⟨j,e⟩
  · exact ⟨9,h.symm⟩
  · exact ⟨10,h.symm⟩
  · refine ⟨⟨j.val,by omega⟩,?_⟩
    unfold Names.fn
    simp only [dif_pos j.isLt]
    exact e.symm

noncomputable def Names.perm (s : Names a) : Idx ≃ Idx := Equiv.ofBijective s.fn s.bij

def mid (d x y : Idx) (j : Fin 11) : List Idx := match j.val with
| 0 => [d]
| 1 => [d,x]
| 2 => [x,d]
| 3 => [d,y]
| 4 => [y,d]
| 5 => [d,x,y]
| 6 => [d,y,x]
| 7 => [x,d,y]
| 8 => [x,y,d]
| 9 => [y,d,x]
| _ => [y,x,d]
def row (p q d : Idx) (j : Fin 11) := p::(mid d 9 10 j ++ [q])

theorem insideRow {w : Fin 4} {i j k : Fin 9} {l : List Idx}
    (s : Names a) (h : Legal g)
    (tag : ∀ r : Fin 9, w ∈ Gates r → r=i ∨ r=j ∨ r=k)
    (ne : i ≠ j) (ki : k ≠ i) (kj : k ≠ j)
    (C : Chain g w (a.loc i) (a.loc j) l) (m : a.loc k ∈ l) (last : Hits g (a.loc j) w) :
    ∃ t, l = (row ⟨i.val,by omega⟩ ⟨j.val,by omega⟩ ⟨k.val,by omega⟩ t).map s.perm := by
  have nm := (chain_mem C).2.2
  obtain ⟨u,rfl⟩ := chainForm C (fun eq => ne (a.inj eq))
  have d := List.nodup_cons.mp nm
  have b : a.loc k ∈ u := by
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at m
    exact (m.resolve_left (fun eq => ki (a.inj eq))).resolve_right (fun eq => kj (a.inj eq))
  have unique : u.Nodup := d.2.of_append_left
  have extra : ∀ v ∈ u, v=a.loc k ∨ v=s.x ∨ v=s.y := by
    intro v hv
    rcases s.full v with vx|vy|⟨r,eq⟩
    · exact Or.inr (Or.inl vx)
    · exact Or.inr (Or.inr vy)
    subst v
    have z : a.loc r ∈ u ++ [a.loc j] := List.mem_append.mpr (Or.inl hv)
    have p := chainTouch h C last (List.mem_cons_of_mem _ z)
    rcases tag r ((a.gates r w).mp p) with rfl|rfl|rfl
    · exact (d.1 z).elim
    · have dd := (List.nodup_append.mp d.2).2.2
      exact (dd hv (by simp)).elim
    · exact Or.inl rfl
  have mapEq (p : Fin 9) : s.perm ⟨p.val,by omega⟩ = a.loc p := by
    change s.fn _ = _
    unfold Names.fn
    simp only [dif_pos p.isLt]
  have xEq : s.perm 9 = s.x := rfl
  have yEq : s.perm 10 = s.y := rfl
  have e := tripleChoice unique b extra
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  have helper (v : Fin 11)
      (eq : u = (mid (⟨k.val,by omega⟩ : Idx) 9 10 v).map s.perm) :
      a.loc i :: (u ++ [a.loc j]) =
         (row ⟨i.val,by omega⟩ ⟨j.val,by omega⟩ ⟨k.val,by omega⟩ v).map s.perm := by
    simp only [row,List.map_cons,List.map_append,List.map_nil,mapEq,eq]
  rcases e with e|e|e|e|e|e|e|e|e|e|e
  · exact ⟨0,helper 0 (by rw [e];simp [mid,mapEq,xEq,yEq])⟩
  · exact ⟨1,helper 1 (by rw [e];simp [mid,mapEq,xEq,yEq])⟩
  · exact ⟨2,helper 2 (by rw [e];simp [mid,mapEq,xEq,yEq])⟩
  · exact ⟨3,helper 3 (by rw [e];simp [mid,mapEq,xEq,yEq])⟩
  · exact ⟨4,helper 4 (by rw [e];simp [mid,mapEq,xEq,yEq])⟩
  · exact ⟨5,helper 5 (by rw [e];simp [mid,mapEq,xEq,yEq])⟩
  · exact ⟨6,helper 6 (by rw [e];simp [mid,mapEq,xEq,yEq])⟩
  · exact ⟨7,helper 7 (by rw [e];simp [mid,mapEq,xEq,yEq])⟩
  · exact ⟨8,helper 8 (by rw [e];simp [mid,mapEq,xEq,yEq])⟩
  · exact ⟨9,helper 9 (by rw [e];simp [mid,mapEq,xEq,yEq])⟩
  · exact ⟨10,helper 10 (by rw [e];simp [mid,mapEq,xEq,yEq])⟩

structure Code where
 left : Fin 11
 base : Fin 11
 right : Fin 11
 top : Fin 11
def Codes (f : Frame g) (p : Idx ≃ Idx) (a : Code) :=
  f.left = (row 0 3 4 a.left).map p ∧
  f.base = (row 0 1 5 a.base).map p ∧
  f.right = (row 1 2 6 a.right).map p ∧
  f.top = (row 3 2 7 a.top).map p

theorem encode (h : Legal g) (f : Frame g) : ∃ σ a, Codes f σ a := by
  obtain ⟨a⟩ := anchors h f
  obtain ⟨s⟩ := names a
  obtain ⟨l,hl⟩ := insideRow (w:=0) (i:=0) (j:=3) (k:=4) s h (by decide)
    (by decide) (by decide) (by decide) f.l a.lm (sym h (links h f.cd).1)
  obtain ⟨b,hb⟩ := insideRow (w:=1) (i:=0) (j:=1) (k:=5) s h (by decide)
    (by decide) (by decide) (by decide) f.d a.bm (links h f.cb).2.2
  obtain ⟨r,hr⟩ := insideRow (w:=2) (i:=1) (j:=2) (k:=6) s h (by decide)
    (by decide) (by decide) (by decide) f.r a.rm (links h f.cc).1
  obtain ⟨t,ht⟩ := insideRow (w:=3) (i:=3) (j:=2) (k:=7) s h (by decide)
    (by decide) (by decide) (by decide) f.t a.tm (links h f.cc).2.2
  exact ⟨s.perm,⟨l,b,r,t⟩,hl,hb,hr,ht⟩
#print axioms encode
end Square11.Geometry.Scan

import Records
import Full
import Forest
namespace Square11.Geometry.Scan
noncomputable section
open Classical
set_option maxHeartbeats 1800000
variable {g : Diagram} {n : ℕ} {E : Fin n → Event} {f : Frame g}
variable {a b c i j k : Idx}
variable {T : Finset (Fin n)} {π : Idx ≃ Idx} {s : Board}
set_option exponentiation.threshold 4096
open Engine
variable {y : Mask} {r : Rows} {G : FaceTable}

def asTable : Index → Table
 | .leaf l => .leaf l
 | .fork a b => .fork (asTable a) (asTable b)

theorem lookup_correct (t : Index) (z : ℕ) (ne : fetch t z ≠ 0)
    (m : HasKey G (fetch t z)) : Table.found G (asTable t) := by
  induction t generalizing z with
  | leaf l =>
    rw [fetch] at ne m
    cases eq : l[z]? with
    | none => simp [eq] at ne
    | some w =>
      rw [eq] at m
      exact ⟨w,List.mem_of_getElem? eq,m⟩
  | fork a b ia ib =>
    rw [fetch] at ne m
    split at ne
    · next h => rw [if_pos h] at m;exact Or.inl (ia _ ne m)
    · next h => rw [if_neg h] at m;exact Or.inr (ib _ ne m)

theorem specialMotif (h : PermFaces G) (m : HasKey G special) : Motif G := by
  have flip {a b c} (e : G a b c) := (h _ _ _ e).1
  have roll {a b c} (e : G a b c) := (h _ _ _ e).2
  exact ⟨m 4,m 11,m 3,flip (m 1),roll (flip (m 16)),flip (m 5),m 7,
    roll (m 17),m 10,flip (m 8),flip (roll (m 23)),flip (m 12),m 0,
    roll (roll (m 22))⟩

def NoDiag (y : Mask) := ∀ x : ℕ, x<11 → y.f.testBit (256*x+16*x+x) = false

theorem NoDiag.push (q : NoDiag y) (ne : i ≠ j) (w : Allowed s i j k) :
    NoDiag (Engine.push y i.val j.val k.val) := by
  intro x hx
  have aux (a b c : Idx) (d : a ≠ b) :
      (faces a.val b.val c.val).testBit (256*x+16*x+x) = false := by
    have neq (u v z : Idx) (n : u ≠ v) :
        256*u.val+16*v.val+z.val ≠ 256*x+16*x+x := by
      intro e
      have e1 : u.val=x := by omega
      have e2 : v.val=x := by omega
      exact n (Fin.ext (e1.trans e2.symm))
    simp [faces,Nat.testBit_or,Nat.testBit_two_pow,neq a b c d,neq b a c d.symm]
  simp only [Engine.push,Engine.tri,Nat.testBit_or,q x hx,aux i j k ne,aux j k i w.2.1,
    aux k i j w.1.symm];rfl

theorem nonzero {w p t : ℕ} (q : NoDiag y) (ok : leaf y.f w p t = true) : w ≠ 0 := by
  rintro rfl
  simp only [leaf,Bool.and_eq_true] at ok
  have e := List.all_eq_true.mp ok.2 0 (by decide)
  have d := q (pm p 0) (by simp [pm];omega)
  simp [atFace,SweepKey.label,d] at e

theorem success {z p t : ℕ} (a : Records s y r) (q : NoDiag y)
    (ok : leaf y.f (lookup z) p t=true) : Certified r s := by
  intro G h b v
  obtain ⟨σ,m⟩ := bitLeaf (a _ h b v) ok
  have ne := nonzero q ok
  refine ⟨σ,?_⟩
  unfold lookup at ne m
  split at ne
  · next e =>
    rw [if_pos e] at m
    exact Or.inl (specialMotif (fun _ _ _ f => h _ _ _ f) m)
  · next e =>
    rw [if_neg e] at m
    exact Or.inr (lookup_correct full _ ne m)
#print axioms success
end
end Square11.Geometry.Scan

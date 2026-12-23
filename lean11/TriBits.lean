import Records
namespace Square11.Geometry.Scan
noncomputable section
open Classical
set_option maxHeartbeats 1800000
variable {g : Diagram} {n : ℕ} {E : Fin n → Event} {f : Frame g}
variable {a b c i j k : Idx}
variable {T : Finset (Fin n)} {π : Idx ≃ Idx} {s : Board}
open Engine
variable {G : FaceTable}

theorem triPair (h : PermFaces G) {x y z : ℕ} (lx : x<15) (ly : y<15) (lz : z<15)
    (e : G (node x) (node y) (node z)) : ValidBits G (faces x y z) := by
  intro a b c ha hb hc v
  have decode (i j : ℕ) (li : i<15) (lj : j<15) (m : 256*i+16*j+z=256*a+16*b+c) :
      a=i ∧ b=j ∧ c=z := by
    have u : a=i := by omega
    have d : b=j := by omega
    exact ⟨u,d,by omega⟩
  simp only [faces,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at v
  rcases v with v|v
  · obtain ⟨rfl,rfl,rfl⟩ := decode x y lx ly v;exact e
  · obtain ⟨rfl,rfl,rfl⟩ := decode y x ly lx v;exact (h _ _ _ e).1

theorem unionBits {a b : ℕ} (p : ValidBits G a) (q : ValidBits G b) :
    ValidBits G (a ||| b) := by
  intro i j k x y z v
  rw [Nat.testBit_or,Bool.or_eq_true] at v
  exact v.elim (p _ _ _ x y z) (q _ _ _ x y z)

theorem triValid (h : PermFaces G) (x y z : ℕ) (lx : x<15) (ly : y<15) (lz : z<15)
    (e : G (node x) (node y) (node z)) : ValidBits G (Engine.tri x y z) := by
  have r := (h _ _ _ e).2
  exact unionBits (unionBits (triPair h lx ly lz e) (triPair h ly lz lx r))
    (triPair h lz lx ly (h _ _ _ r).2)

theorem nextPair {R : Idx → Idx → Prop} {l : List Idx} (p : List.Chain' R (i::j::l)) :
    R i j ∧ List.Chain' R (j::l) := List.chain'_cons.mp p
#print axioms triValid
end
end Square11.Geometry.Scan

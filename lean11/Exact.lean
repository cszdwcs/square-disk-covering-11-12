import Book
namespace Square11
set_option maxHeartbeats 8000000
structure Stress where
  a0 : ℝ
  b0 : ℝ
  h0 : ℝ
  a1 : ℝ
  b1 : ℝ
  h1 : ℝ
  a2 : ℝ
  b2 : ℝ
  h2 : ℝ
  a3 : ℝ
  b3 : ℝ
  h3 : ℝ
  a4 : ℝ
  b4 : ℝ
  h4 : ℝ
  a5 : ℝ
  b5 : ℝ
  h5 : ℝ
  a6 : ℝ
  b6 : ℝ
  h6 : ℝ
  a7 : ℝ
  b7 : ℝ
  h7 : ℝ

def Stress.Valid (z : Stress) (ρ : ℝ) : Prop :=
  0 ≤ z.h0 ∧ z.a0^2+z.b0^2 ≤ z.h0^2 ∧
  0 ≤ z.h1 ∧ z.a1^2+z.b1^2 ≤ z.h1^2 ∧
  0 ≤ z.h2 ∧ z.a2^2+z.b2^2 ≤ z.h2^2 ∧
  0 ≤ z.h3 ∧ z.a3^2+z.b3^2 ≤ z.h3^2 ∧
  0 ≤ z.h4 ∧ z.a4^2+z.b4^2 ≤ z.h4^2 ∧
  0 ≤ z.h5 ∧ z.a5^2+z.b5^2 ≤ z.h5^2 ∧
  0 ≤ z.h6 ∧ z.a6^2+z.b6^2 ≤ z.h6^2 ∧
  0 ≤ z.h7 ∧ z.a7^2+z.b7^2 ≤ z.h7^2 ∧
  z.a0+z.a2 = 0 ∧
  z.b0+z.b2 = 0 ∧
  z.a1+z.a4+z.a5 = 0 ∧
  z.b1+z.b4+z.b5 = 0 ∧
  z.a3+z.a6 = 0 ∧
  z.a0+z.a1 = 0 ∧
  z.b2+z.b3 = 0 ∧
  z.a5+z.a6+z.a7 = 0 ∧
  z.b5+z.b6+z.b7 = 0 ∧
  z.h0+z.h1+z.h2+z.h3+z.h4+z.h5+z.h6+z.h7 = 1 ∧
  z.b3 + z.b6 + z.a7 + z.b7 - z.a4 = 2*ρ

theorem halfsupport (z : Stress) (ρ : ℝ) (hw : z.Valid ρ)
    (A B E K : Pt) (m r : ℝ) (hr : 0 ≤ r) (hc : Contact A B E K m r) :
    (z.b3+z.b6)*E.2 + z.a7*K.1 + z.b7*K.2 - z.a4*m ≤ r := by
  obtain ⟨s,t,p,q,d0,d1,d2,d3,d4,d5,d6,d7⟩ := hc
  obtain ⟨h0,a0,h1,a1,h2,a2,h3,a3,h4,a4,h5,a5,h6,a6,h7,a7,z0,z1,z2,z3,z4,z5,z6,z7,z8,tot,_⟩ := hw
  have e0 := projection z.a0 z.b0 (A.1-s) (A.2-0) r z.h0 hr h0 a0 d0
  have e1 := projection z.a1 z.b1 (B.1-s) (B.2-0) r z.h1 hr h1 a1 d1
  have e2 := projection z.a2 z.b2 (A.1-0) (A.2-t) r z.h2 hr h2 a2 d2
  have e3 := projection z.a3 z.b3 (E.1-0) (E.2-t) r z.h3 hr h3 a3 d3
  have e4 := projection z.a4 z.b4 (B.1-m) (B.2-0) r z.h4 hr h4 a4 d4
  have e5 := projection z.a5 z.b5 (B.1-p) (B.2-q) r z.h5 hr h5 a5 d5
  have e6 := projection z.a6 z.b6 (E.1-p) (E.2-q) r z.h6 hr h6 a6 d6
  have e7 := projection z.a7 z.b7 (K.1-p) (K.2-q) r z.h7 hr h7 a7 d7
  linear_combination e0 + e1 + e2 + e3 + e4 + e5 + e6 + e7 - A.1*z0 - A.2*z1 - B.1*z2 - B.2*z3 - E.1*z4 + s*z5 + t*z6 + p*z7 + q*z8 + r*tot

theorem exact_survivor (z : Stress) (ρ : ℝ) (hw : z.Valid ρ)
    (c : Fin 11 → Pt) (r : ℝ) (hr : 0 ≤ r) (h : Survivor c r) : ρ ≤ r := by
  obtain ⟨m,t,a,b,d,e⟩ := h
  have l1 := halfsupport z ρ hw _ _ _ _ _ _ hr a
  have l2 := halfsupport z ρ hw _ _ _ _ _ _ hr b
  have l3 := halfsupport z ρ hw _ _ _ _ _ _ hr d
  have l4 := halfsupport z ρ hw _ _ _ _ _ _ hr e
  simp only [flipX,flipY,halfTurn] at l2 l3 l4
  have eq : z.b3 + z.b6 + z.a7 + z.b7 - z.a4 = 2*ρ := by
    unfold Stress.Valid at hw
    exact hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  linarith only [l1,l2,l3,l4,eq]

theorem exact_of_reduction (t : Book) (ok : t.Checked) (red : BoundaryReduction t)
    (ρ : ℝ) (hlt : ρ < 21251650/100000000)
    (z : Stress) (hz : z.Valid ρ) (u : Fin 11 → Pt) (hu : Cover u ρ) :
    Optimal u ρ := by
  refine ⟨hu,?_⟩
  intro c r hc
  by_contra! bad
  let s := (r+ρ)/2
  have h1 : r < s := by dsimp [s];linarith
  have h2 : s < ρ := by dsimp [s];linarith
  obtain ⟨b,hb,_,h⟩ := red c r hc s h1 (lt_trans h2 hlt)
  rcases h with hf|hw
  · exact (not_le_of_gt h2) (exact_survivor z ρ hz b s hb.1 hf)
  · exact (not_lt_of_ge (lt_trans h2 hlt).le) (t.reject ok s hb.1 (t.forget b s hw))
#print axioms exact_survivor
#print axioms exact_of_reduction
end Square11

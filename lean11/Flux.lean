import Base
namespace Square11.Root
noncomputable section
open Classical
set_option maxHeartbeats 3000000

def up (p a : Pt) := p.2 < a.2 ∨ (p.2=a.2 ∧ a.2 ≠ 0)
def crosses (p a b : Pt) := 0 < det a b p ∨ (det a b p=0 ∧ p.1 ≠ 0)
def cut (p a b : Pt) : ℝ := if ¬up p a ∧ up p b ∧ crosses p a b then 1 else 0
def flux (p a b : Pt) := cut p a b - cut p b a
def potential (p o a : Pt) : ℝ := if up p a ∧ p.1 < o.1 then 1 else 0
def dot (p o a : Pt) := (o.1-p.1)*(a.1-p.1)+(o.2-p.2)*(a.2-p.2)

variable {p a b o : Pt} {r : ℝ}
theorem outside (h : r < D p o) (v : D a o ≤ r) : 0 < dot p o a := by
  unfold D at *
  unfold dot
  nlinarith [sq_nonneg (a.1-p.1),sq_nonneg (a.2-p.2)]

theorem testCross (u : ¬up p a) (v : up p b) (h : 0 < dot p o a) (g : 0 < dot p o b) :
    crosses p a b ↔ p.1 < o.1 := by
  have la : a.2 ≤ p.2 := le_of_not_gt fun e => u (Or.inl e)
  have lb : p.2 ≤ b.2 := v.elim le_of_lt (fun w => w.1.le)
  have ne : a.2 ≠ b.2 := by
    intro e;apply u;unfold up at *;rwa [e]
  have pos : 0 < (b.2-p.2)*dot p o a + (p.2-a.2)*dot p o b := by
    rcases la.eq_or_lt with e|e
    · have s : p.2 < b.2 := lt_of_le_of_ne lb (by rw [←e];exact ne)
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr s) h)
        (mul_nonneg (sub_nonneg.mpr la) g.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr lb) h.le)
        (mul_pos (sub_pos.mpr e) g)
  have z : 0 < (o.1-p.1)*det a b p := by
    rw [show (o.1-p.1)*det a b p = (b.2-p.2)*dot p o a + (p.2-a.2)*dot p o b by
      unfold dot det;ring];exact pos
  rcases mul_pos_iff.mp z with ⟨l,m⟩|⟨l,m⟩
  · exact iff_of_true (Or.inl m) (sub_pos.mp l)
  · exact iff_of_false (fun t => (not_le_of_gt (show 0 < -det a b p by linarith)) (by linarith [show det a b p ≥ 0 from t.elim le_of_lt (fun e => e.1.ge)])) (by linarith)

theorem diskFlux (h : r < D p o) (x : D a o ≤ r) (y : D b o ≤ r) :
    flux p a b = potential p o b - potential p o a := by
  have l := outside h x
  have t := outside h y
  by_cases u : up p a <;> by_cases v : up p b
  · simp [flux,cut,potential,u,v]
  · simp [flux,cut,potential,u,v,testCross v u t l]
  · simp [flux,cut,potential,u,v,testCross u v l t]
  · simp [flux,cut,potential,u,v]
#print axioms diskFlux
end
end Square11.Root

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace Square11
abbrev Pt := ℝ × ℝ
def D (u v : Pt) : ℝ := (u.1-v.1)^2+(u.2-v.2)^2
def Q (x : Pt) : Prop := 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1
def Cover (c : Fin 11 → Pt) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ p : Pt, Q p → ∃ i, D p (c i) ≤ r^2
def Optimal (c : Fin 11 → Pt) (r : ℝ) : Prop :=
  Cover c r ∧ ∀ (b : Fin 11 → Pt) (s : ℝ), Cover b s → r ≤ s
def det (a b p : Pt) : ℝ := (b.1-a.1)*(p.2-a.2)-(b.2-a.2)*(p.1-a.1)
theorem tri (a b c p o : Pt) (R : ℝ)
    (h : 0 < det a b c) (ha : D a o ≤ R) (hb : D b o ≤ R) (hc : D c o ≤ R)
    (ab : 0 ≤ det a b p) (bc : 0 ≤ det b c p) (ca : 0 ≤ det c a p) : D p o ≤ R := by
  have aux : ∀ x, 0 ≤ D x p := fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have id : det a b c * (R - D p o) =
      det a b p * (R - D c o + D c p) + det b c p * (R - D a o + D a p)
      + det c a p * (R - D b o + D b p) := by unfold D det; ring
  have pos : 0 ≤ det a b c * (R - D p o) := by
    rw [id]
    exact add_nonneg (add_nonneg (mul_nonneg ab (add_nonneg (sub_nonneg.mpr hc) (aux c)))
      (mul_nonneg bc (add_nonneg (sub_nonneg.mpr ha) (aux a))))
      (mul_nonneg ca (add_nonneg (sub_nonneg.mpr hb) (aux b)))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right pos h)
#print axioms tri
end Square11

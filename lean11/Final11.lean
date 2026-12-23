import Verified
import Isolate
import Reflect
namespace Square11.Root
noncomputable section
open Square11.Geometry.Scan

/-- The unique solution in the specified rational box of the 18 polynomial equations. -/
def root11 : V := Classical.choose isolated.exists

theorem specification : Near root11 ∧ RootEq root11 :=
  Classical.choose_spec isolated.exists

/-- The positive square root of coordinate 9 of the isolated solution. -/
def rho11 : ℝ := Classical.choose (radius root11 specification.1)
theorem positive_radius : 0 < rho11 ∧ rho11 < 21251650/100000000 ∧ rho11^2=root11 9 :=
  Classical.choose_spec (radius root11 specification.1)

def configuration11 : Fin 11 → Pt := conf root11

theorem optimal11 : Optimal configuration11 rho11 :=
  optimal_if_certified boundary_verified rho11 positive_radius.2.1 (weight root11 rho11)
    (dualExact root11 specification.1 specification.2 rho11 positive_radius.1 positive_radius.2.2)
    configuration11
    (exactCover root11 specification.1 specification.2 rho11 positive_radius.1 positive_radius.2.2)

theorem interval11 : lower < rho11 ∧ rho11 ≤ rad ∧ rad-lower = (1:ℝ)/10^38 :=
  ⟨bracket_verified.1 _ _ optimal11.1,optimal11.2 _ _ upper,bracket_verified.2.2⟩

theorem solution11 :
    Cover configuration11 rho11 ∧
    ∀ (c : Fin 11 → ℝ × ℝ) (r : ℝ), Cover c r → rho11 ≤ r := optimal11

#print axioms isolated
#print axioms missing_empty
#print axioms positive_radius
#print axioms optimal11
#print axioms interval11
#print axioms solution11
end
end Square11.Root

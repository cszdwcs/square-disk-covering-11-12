import Bound18
import Inv18
namespace Square11.Root
noncomputable section
def rhs (e : V) : V := fun i => -res i - quad e i
def step (e : V) : V := invJ (rhs e)
theorem stepSelf (x : V) (a : Box x) : Box (step x) := by
  have m (i : I) : |rhs x i - (fun _ : I => (0:ℝ)) i| ≤ 1/10^11 := by
    simp only [rhs,sub_zero]
    have h := abs_sub (-res i) (quad x i)
    rw [abs_neg] at h
    have q := (qb a a i).1
    unfold eps at q
    linarith [residual i]
  intro i
  have h := boundInv (u:=rhs x) (v:=fun _ => 0) (d:=1/10^11) (by norm_num) m i
  rw [invZero,sub_zero] at h
  unfold step eps
  linarith

theorem stepShrink (x y : V) (a : Box x) (b : Box y) :
    dist (step x) (step y) ≤ dist x y/2 := by
  have l := dist_nonneg (x:=x) (y:=y)
  have m (i : I) : |rhs x i-rhs y i| ≤ 40*eps*dist x y := by
    unfold rhs
    rw [show -res i - quad x i - (-res i - quad y i) = -(quad x i - quad y i) by ring,abs_neg]
    exact (qb a b i).2
  apply (dist_pi_le_iff (by linarith : 0 ≤ dist x y/2)).mpr
  intro i
  rw [Real.dist_eq]
  have h := boundInv (u:=rhs x) (v:=rhs y) (d:=40*eps*dist x y)
    (mul_nonneg (mul_nonneg (by norm_num) epsPos.le) l) m i
  unfold eps at h
  unfold step
  linarith

def Near (x : V) := ∀ i, |x i-z0 i| ≤ eps
theorem algebraicRoot : ∃ x : V, Near x ∧ ∀ i, sysF x i=0 := by
  obtain ⟨e,b,f⟩ := smallFixed step stepSelf stepShrink
  refine ⟨fun j => z0 j + e j,fun i => by simpa using b i,?_⟩
  intro i
  have z : jac e i = rhs e i := calc
    _ = jac (step e) i := by rw [f]
    _ = _ := rightInv _ _
  rw [expandF,z];unfold rhs;ring
#print axioms algebraicRoot
end
end Square11.Root

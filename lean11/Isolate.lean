import DualExact
import Left18
namespace Square11.Root
noncomputable section
theorem correction (x : V) (b : Near x) (h : RootEq x) :
    Box (fun j => x j-z0 j) ∧ step (fun j => x j-z0 j) = (fun j => x j-z0 j) := by
  let e : V := fun j => x j-z0 j
  have w : rhs e = jac e := by
    funext i
    have v := expandF e i
    rw [show (fun j => z0 j+e j) = x by funext j;dsimp [e];ring,h i] at v
    unfold rhs;linarith
  refine ⟨b,?_⟩
  change invJ (rhs e) = e
  rw [w]
  exact funext (leftInv e)

theorem isolated : ∃! x : V, Near x ∧ RootEq x := by
  obtain ⟨x,b,h⟩ := algebraicRoot
  refine ⟨x,⟨b,h⟩,?_⟩
  rintro y ⟨c,g⟩
  obtain ⟨m,u⟩ := correction x b h
  obtain ⟨n,v⟩ := correction y c g
  have l := stepShrink _ _ m n
  rw [u,v] at l
  have e := dist_eq_zero.mp (show dist (fun j => x j-z0 j) (fun j => y j-z0 j)=0 by
    linarith [dist_nonneg (x:=fun j => x j-z0 j) (y:=fun j => y j-z0 j)])
  funext i
  exact sub_left_inj.mp (congrFun e.symm i)
#print axioms isolated
end
end Square11.Root

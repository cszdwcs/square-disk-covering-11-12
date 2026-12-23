import Matrix18
import System18
namespace Square11.Root
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 10000

theorem leftInv (x : V) (i : I) : invJ (jac x) i=x i := by
  fin_cases i
  · change invJ (jac x) 0=x 0;simp only [jac,invJ];ring
  · change invJ (jac x) 1=x 1;simp only [jac,invJ];ring
  · change invJ (jac x) 2=x 2;simp only [jac,invJ];ring
  · change invJ (jac x) 3=x 3;simp only [jac,invJ];ring
  · change invJ (jac x) 4=x 4;simp only [jac,invJ];ring
  · change invJ (jac x) 5=x 5;simp only [jac,invJ];ring
  · change invJ (jac x) 6=x 6;simp only [jac,invJ];ring
  · change invJ (jac x) 7=x 7;simp only [jac,invJ];ring
  · change invJ (jac x) 8=x 8;simp only [jac,invJ];ring
  · change invJ (jac x) 9=x 9;simp only [jac,invJ];ring
  · change invJ (jac x) 10=x 10;simp only [jac,invJ];ring
  · change invJ (jac x) 11=x 11;simp only [jac,invJ];ring
  · change invJ (jac x) 12=x 12;simp only [jac,invJ];ring
  · change invJ (jac x) 13=x 13;simp only [jac,invJ];ring
  · change invJ (jac x) 14=x 14;simp only [jac,invJ];ring
  · change invJ (jac x) 15=x 15;simp only [jac,invJ];ring
  · change invJ (jac x) 16=x 16;simp only [jac,invJ];ring
  · change invJ (jac x) 17=x 17;simp only [jac,invJ];ring
#print axioms leftInv
end
end Square11.Root

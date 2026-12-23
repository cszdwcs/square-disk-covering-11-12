import Rims
import Checked
import Parts.p1x395
import Parts.p2x109
import Parts.p3x14
import Parts.p6x29
import Plan7
import Parts.p10x19
import Parts.p11x38
import Plan17
import Plan25
import Plan27
import Parts.p29x45
import Plan36

namespace Square11.Geometry.Scan
open Engine
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def Completed (r : Rows) := ∃ m : ℕ, (∀ i : Idx, present r i → i.val < m) ∧
  Search (Certified r) (startBoard r m)
theorem finish {r : Rows} {y : Mask} (a : initCheck r y=true)
    (b : (List.range 11).all (fun x => !y.f.testBit (256*x+16*x+x)) = true)
    (f : Records (startBoard r y.m) y r)
    {p : Plan} (ok : check lookup p y none=true) : Completed r := by
  obtain ⟨l,t⟩ := fromInit a
  have q : NoDiag y := by
    intro x hx
    have e := List.all_eq_true.mp b x (List.mem_range.mpr hx)
    simpa using e
  exact ⟨_,l,checkedPlan p none t f q ok⟩
theorem complete_forest : Forest := by
  change ∀ r ∈ ([row1,row2,row3,row6,row7,row10,row11,row17,row25,row27,row29,row36] : List Rows), Completed r
  intro r m
  rcases List.mem_cons.mp m with e|m
  · rw [e];exact finish start1 diag1 faces1 okp1x395
  rcases List.mem_cons.mp m with e|m
  · rw [e];exact finish start2 diag2 faces2 okp2x109
  rcases List.mem_cons.mp m with e|m
  · rw [e];exact finish start3 diag3 faces3 okp3x14
  rcases List.mem_cons.mp m with e|m
  · rw [e];exact finish start6 diag6 faces6 okp6x29
  rcases List.mem_cons.mp m with e|m
  · rw [e];exact finish start7 diag7 faces7 ok7
  rcases List.mem_cons.mp m with e|m
  · rw [e];exact finish start10 diag10 faces10 okp10x19
  rcases List.mem_cons.mp m with e|m
  · rw [e];exact finish start11 diag11 faces11 okp11x38
  rcases List.mem_cons.mp m with e|m
  · rw [e];exact finish start17 diag17 faces17 ok17
  rcases List.mem_cons.mp m with e|m
  · rw [e];exact finish start25 diag25 faces25 ok25
  rcases List.mem_cons.mp m with e|m
  · rw [e];exact finish start27 diag27 faces27 ok27
  rcases List.mem_cons.mp m with e|m
  · rw [e];exact finish start29 diag29 faces29 okp29x45
  rcases List.mem_cons.mp m with e|m
  · rw [e];exact finish start36 diag36 faces36 ok36

  contradiction
theorem missing_empty : IsEmpty (Missing catalogue) := empty_of_forest complete_forest

theorem boundary_verified : BoundaryReduction catalogue := boundary_of_empty missing_empty

theorem bracket_verified :
    (∀ (c : Config) (r : ℝ), Cover c r → lower < r) ∧
    Cover centers rad ∧ rad-lower = (1:ℝ)/10^38 :=
  strict_interval_if_empty missing_empty

#print axioms complete_forest
#print axioms missing_empty
#print axioms boundary_verified
#print axioms bracket_verified
end Square11.Geometry.Scan

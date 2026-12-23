import Tracks
namespace Square11.Geometry.Scan
noncomputable section
open Classical
set_option maxHeartbeats 1800000
variable {g : Diagram} {n : ℕ} {E : Fin n → Event} {f : Frame g}
variable {a b c i j k : Idx}
variable {T : Finset (Fin n)} {π : Idx ≃ Idx} {s : Board}
open Engine
def lineNum (i j : Idx) (l : List Idx) :=
  ((steps l).map (fun v =>
    if (v.1=i ∧ v.2=j) ∨ (v.1=j ∧ v.2=i) then 1 else 0 : (Idx × Idx) → ℕ)).sum
def num (r : Rows) (i j : Idx) :=
  if (i ∈ r.1 ∧ j ∈ r.2.2.1) ∨ (j ∈ r.1 ∧ i ∈ r.2.2.1) ∨
     (i ∈ r.2.1 ∧ j ∈ r.2.2.2) ∨ (j ∈ r.2.1 ∧ i ∈ r.2.2.2) then 2 else
  lineNum i j r.1+lineNum i j r.2.1+lineNum i j r.2.2.1+lineNum i j r.2.2.2
theorem loadNum (r : Rows) (m : ℕ) (i j : Idx) :
    (startBoard r m).load i j = num r i j := by
  have e (l : List Idx) : lineNum i j l = lineCount i j l := by
    unfold lineNum lineCount
    congr 1
    refine List.map_congr_left fun v _ => ?_
    unfold onEdge count PairAt
    split <;> simp_all
  simp only [num,e,startBoard,perimeter,across]

def initCheck (r : Rows) (y : Mask) :=
  (y.n == 24-totalLen r) &&
  (List.finRange 11).all fun i =>
    decide ((i ∈ r.1 ∨ i ∈ r.2.1 ∨ i ∈ r.2.2.1 ∨ i ∈ r.2.2.2) → i.val < y.m) &&
    (List.finRange 11).all fun j =>
      let t := num r i j
      decide (t = num r j i ∧ (i ≠ j → t ≤ 2) ∧
        (i ≠ j → (y.o.testBit (pos i.val j.val) = true ↔ t=1)) ∧
        (y.d.testBit (pos i.val j.val) = true ↔ i=j ∨ t=2))
theorem fromInit {r : Rows} {y : Mask} (ok : initCheck r y=true) :
    (∀ i : Idx, present r i → i.val < y.m) ∧ Tracks (startBoard r y.m) y := by
  simp only [initCheck,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at ok
  have h (i j : Idx) := (ok.2 i (by simp)).2 j (by simp)
  refine ⟨fun i => (ok.2 i (by simp)).1,rfl,ok.1,?_,?_,?_,?_⟩
  · intro i j;rw [loadNum,loadNum];exact (h i j).1
  · intro i j;rw [loadNum];exact (h i j).2.1
  · intro i j;rw [loadNum];exact (h i j).2.2.1
  · intro i j;rw [loadNum];exact (h i j).2.2.2
#print axioms fromInit
end
end Square11.Geometry.Scan

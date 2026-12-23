import Tree
namespace Square11.Geometry.Scan
noncomputable section
open Classical
set_option maxHeartbeats 1800000
variable {g : Diagram} {n : ℕ} {E : Fin n → Event} {f : Frame g}
variable {a b c i j k : Idx}
variable {T : Finset (Fin n)} {π : Idx ≃ Idx} {s : Board}

def present (r : Rows) (i : Idx) :=
  i ∈ r.1 ∨ i ∈ r.2.1 ∨ i ∈ r.2.2.1 ∨ i ∈ r.2.2.2

def across (r : Rows) (i j : Idx) :=
  (i ∈ r.1 ∧ j ∈ r.2.2.1) ∨ (j ∈ r.1 ∧ i ∈ r.2.2.1) ∨
  (i ∈ r.2.1 ∧ j ∈ r.2.2.2) ∨ (j ∈ r.2.1 ∧ i ∈ r.2.2.2)

def perimeter (r : Rows) (i j : Idx) :=
  lineCount i j r.1 + lineCount i j r.2.1 + lineCount i j r.2.2.1 + lineCount i j r.2.2.2

def totalLen (r : Rows) := r.1.length+r.2.1.length+r.2.2.1.length+r.2.2.2.length

def startBoard (r : Rows) (m : ℕ) : Board where
  cap := m
  fuel := 24-totalLen r
  load i j := if across r i j then 2 else perimeter r i j
  seen _ _ _ := False

theorem lineMap (π : Idx ≃ Idx) (i j : Idx) (l : List Idx) :
    lineCount (π i) (π j) (l.map π) = lineCount i j l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      change onEdge (π i) (π j) (π a) (π b) + lineCount (π i) (π j) ((b::t).map π) =
        onEdge i j a b + lineCount i j (b::t)
      rw [ih]
      simp [onEdge,PairAt]

theorem lineSnoc (l : List Idx) (a b i j : Idx) :
    lineCount i j (l ++ [a,b]) = lineCount i j (l ++ [a]) + onEdge i j a b := by
  induction l with
  | nil => change onEdge i j a b + 0 = 0 + onEdge i j a b;simp
  | cons x l ih =>
    cases l with
    | nil => change onEdge i j x a + (onEdge i j a b + 0) = (onEdge i j x a + 0) + _;simp
    | cons y t =>
      change onEdge i j x y + lineCount i j ((y::t) ++ [a,b]) =
        onEdge i j x y + lineCount i j ((y::t) ++ [a]) + _
      rw [ih,add_assoc]

theorem lineRev (i j : Idx) (l : List Idx) : lineCount i j l.reverse = lineCount i j l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      rw [List.reverse_cons,List.reverse_cons,List.append_assoc]
      rw [List.reverse_cons] at ih
      change lineCount i j (t.reverse ++ [b,a]) = onEdge i j a b + lineCount i j (b::t)
      rw [lineSnoc,ih,add_comm]
      have eq : PairAt i j b a ↔ PairAt i j a b := by unfold PairAt;tauto
      simp only [onEdge,eq]

theorem normalized {r : Rows} {d : Fin 8}
    (eq : frameRow f = rename π (oriented d r)) (i j : Idx) :
    (onRim (π i) f ↔ present r i) ∧
    (across (frameRow f) (π i) (π j) ↔ across r i j) ∧
    rimCount (π i) (π j) f = perimeter r i j ∧ budget f = totalLen r := by
  change (present (frameRow f) (π i) ↔ _) ∧ _ ∧
    perimeter (frameRow f) (π i) (π j) = _ ∧ totalLen (frameRow f) = _
  rw [eq]
  fin_cases d <;>
    simp [present,across,rename,oriented,perimeter,totalLen,lineMap,lineRev,
      and_comm,or_assoc,or_left_comm,or_comm,add_left_comm,add_comm,add_assoc]
#print axioms normalized
end
end Square11.Geometry.Scan

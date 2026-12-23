import Anchors
import Mathlib.Data.List.Permutation
namespace Square11.Geometry.Scan
variable {g : Diagram} {f : Frame g}
set_option maxHeartbeats 2400000
def Gates (i : Fin 9) : List (Fin 4) := match i.val with
| 0 => [0,1]
| 1 => [1,2]
| 2 => [2,3]
| 3 => [0,3]
| 4 => [0]
| 5 => [1]
| 6 => [2]
| 7 => [3]
| _ => []
def Anchors.loc (a : Anchors f) (i : Fin 9) : Idx := match i.val with
| 0 => f.A
| 1 => f.B
| 2 => f.C
| 3 => f.D
| 4 => a.l
| 5 => a.b
| 6 => a.r
| 7 => a.t
| _ => a.k
theorem Anchors.gates (a : Anchors f) (i : Fin 9) : Sides g (a.loc i) (Gates i) := by
  fin_cases i
  · exact a.A
  · exact a.B
  · exact a.C
  · exact a.D
  · exact a.L
  · exact a.Btm
  · exact a.R
  · exact a.T
  · exact a.K
theorem distinguish : ∀ i j : Fin 9, (∀ t : Fin 4, t ∈ Gates i ↔ t ∈ Gates j) → i=j := by
  decide +kernel
theorem Anchors.inj (a : Anchors f) : Function.Injective a.loc := by
  intro i j eq
  apply distinguish
  intro t
  rw [←a.gates i t,←a.gates j t,eq]

structure Names (a : Anchors f) where
  x : Idx
  y : Idx
  ne : x ≠ y
  freshX : ∀ i, x ≠ a.loc i
  freshY : ∀ i, y ≠ a.loc i
  full : ∀ k : Idx, k=x ∨ k=y ∨ ∃ i, k=a.loc i

theorem names (a : Anchors f) : Nonempty (Names a) := by
  let D := Finset.univ.image a.loc
  have nine : D.card=9 := by rw [show D= _ from rfl,Finset.card_image_of_injective _ a.inj]; simp
  have two : ((Finset.univ : State) \ D).card=2 := by
    rw [Finset.card_sdiff (Finset.subset_univ _),nine]
    simp [Idx]
  obtain ⟨x,y,hxy,h⟩ := Finset.card_eq_two.mp two
  have aux (k) : k ∉ D ↔ k=x ∨ k=y := by
    have p := Finset.ext_iff.mp h k
    simpa using p
  have e (i) : a.loc i ∈ D := Finset.mem_image_of_mem a.loc (Finset.mem_univ _)
  refine ⟨⟨x,y,hxy,fun i t => ((aux x).mpr (Or.inl rfl)) (t.symm ▸ e i),
     fun i t => ((aux y).mpr (Or.inr rfl)) (t.symm ▸ e i),?_⟩⟩
  intro k
  by_cases w : k ∈ D
  · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp w
    exact Or.inr (Or.inr ⟨i,eq.symm⟩)
  · exact Or.imp id Or.inl ((aux k).mp w)

theorem chainForm {a b : Idx} {w} {l} (c : Chain g w a b l) (h : a ≠ b) :
    ∃ u : List Idx, l = a :: (u ++ [b]) := by
  cases c with
  | one i => contradiction
  | @cons i j k L ne e t =>
    suffices z : ∃ v, L = v ++ [b] by
      obtain ⟨v,rfl⟩ := z;exact ⟨v,rfl⟩
    clear ne e h
    induction t with
    | one => exact ⟨[],rfl⟩
    | @cons a b c l m r v ih =>
      obtain ⟨s,rfl⟩ := ih; exact ⟨a::s,rfl⟩

theorem tripleChoice {u : List Idx} {a b c : Idx}
    (n : u.Nodup) (m : a ∈ u) (e : ∀ t ∈ u, t=a ∨ t=b ∨ t=c) :
    u ∈ [[a],[a,b],[b,a],[a,c],[c,a],[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]] := by
  have sub : u ⊆ [a,b,c] := by intro k h;simpa using e k h
  have sz : u.length ≤ 3 := (n.subperm sub).length_le
  match u with
  | [] => simp at m
  | [i] => simp at m; simp [m]
  | [i,j] =>
    have u := e i (by simp)
    have v := e j (by simp)
    rcases u with rfl|rfl|rfl <;> rcases v with rfl|rfl|rfl <;> simp_all <;> rcases m with rfl|rfl <;> simp
  | [i,j,k] =>
    have u := e i (by simp)
    have v := e j (by simp)
    have w := e k (by simp)
    rcases u with rfl|rfl|rfl <;> rcases v with rfl|rfl|rfl <;>
      rcases w with rfl|rfl|rfl <;> simp_all
  | _::_::_::_::_ => simp at sz
#print axioms names
#print axioms tripleChoice
end Square11.Geometry.Scan

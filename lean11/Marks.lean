import Base
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
namespace Square11
theorem common {u v p : Pt} {r : ℝ} (hu : D u p ≤ r^2) (hv : D v p ≤ r^2) :
    D u v ≤ 4*r^2 := by
  unfold D at *
  nlinarith [sq_nonneg (u.1+v.1-2*p.1),sq_nonneg (u.2+v.2-2*p.2)]

theorem assign {m : ℕ} (P : Fin m → Pt) (hP : ∀ i, Q (P i))
    (c : Fin 11 → Pt) (r : ℝ) (cover : Cover c r) :
    ∃ f : Fin m → Fin 11, ∀ i, D (P i) (c (f i)) ≤ r^2 := by
  exact Classical.axiomOfChoice (fun i => cover.2 (P i) (hP i))

noncomputable def pack (i : Fin 12) : Pt :=
  match i.val with
  | 0 => (0,0)
  | 1 => (2/5,0)
  | 2 => (4/5,0)
  | 3 => (1/5,1/3)
  | 4 => (3/5,1/3)
  | 5 => (1,1/3)
  | 6 => (0,2/3)
  | 7 => (2/5,2/3)
  | 8 => (4/5,2/3)
  | 9 => (1/5,1)
  | 10 => (3/5,1)
  | _ => (1,1)

theorem pack_in (i : Fin 12) : Q (pack i) := by fin_cases i <;> norm_num [Q,pack]
set_option maxHeartbeats 12000000 in
theorem separated (i j : Fin 12) (h : i ≠ j) : 34/225 ≤ D (pack i) (pack j) := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [pack, D]

theorem universal_lower (c : Fin 11 → Pt) (r : ℝ) (cover : Cover c r) : 17/450 ≤ r^2 := by
  obtain ⟨f,hf⟩ := assign pack pack_in c r cover
  obtain ⟨i,j,hij,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have h := hf i
  rw [e] at h
  linarith [common h (hf j), separated i j hij]

def boundary (p : Pt) : Prop := p.1=0 ∨ p.1=1 ∨ p.2=0 ∨ p.2=1

noncomputable def mark (i : Fin 9) : Pt :=
  match i.val with
  | 0 => (0,0)
  | 1 => (1,0)
  | 2 => (1,1)
  | 3 => (0,1)
  | 4 => (0,1/2)
  | 5 => (1/2,0)
  | 6 => (1,1/2)
  | 7 => (1/2,1)
  | _ => (1/2,1/2)
theorem mark_in (i : Fin 9) : Q (mark i) := by fin_cases i <;> norm_num [Q,mark]
set_option maxHeartbeats 8000000 in
theorem apart (i j : Fin 9) (h : i ≠ j) : 1/4 ≤ D (mark i) (mark j) := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [mark,D]
theorem nine (c : Fin 11 → Pt) (r : ℝ) (cover : Cover c r) (hr : r < 1/4) :
    ∃ f : Fin 9 → Fin 11, Function.Injective f ∧ (∀ i, D (mark i) (c (f i)) ≤ r^2) ∧
    ∀ p, boundary p → r^2 < D p (c (f 8)) := by
  obtain ⟨f,h⟩ := assign mark mark_in c r cover
  have h4 : 4*r^2 < 1/4 := by nlinarith [cover.1]
  refine ⟨f,?_,h,?_⟩
  · intro i j e
    by_contra hij
    have h1 := h i
    rw [e] at h1
    linarith [common h1 (h j), apart i j hij]
  · intro p hp
    by_contra! hbad
    have t := common hbad (h 8)
    change (p.1-1/2)^2+(p.2-1/2)^2 ≤ 4*r^2 at t
    rcases hp with k|k|k|k <;> rw [k] at t <;>
      nlinarith [sq_nonneg (p.1-1/2),sq_nonneg (p.2-1/2)]
#print axioms universal_lower
#print axioms nine
end Square11

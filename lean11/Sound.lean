import Balance
namespace Packet
def Incidence (l : List Nat) (r : ℝ) : Prop :=
  ∃ X : Nat → ℝ, X 0 = 0 ∧ X 1 = 1 ∧
    ∀ p ∈ l, (X (x p)-X (u p))^2 + (X (y p)-X (v p))^2 ≤ r^2
theorem estimate (l : List Nat) (g : Nat) (r : ℝ) (hr : 0 ≤ r)
    (ok : l.all valid = true) (X : Nat → ℝ) (hx : X 0 = 0) (hy : X 1 = 1)
    (hcov : ∀ p ∈ l, (X (x p)-X (u p))^2 + (X (y p)-X (v p))^2 ≤ r^2) :
    balR g X l + g ≤ (sum h l:ℝ)*r := by
  induction l with
  | nil => simp [balR, sum,hx,hy]
  | cons p t ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have w : (va p:ℝ)^2+(vb p:ℝ)^2 ≤ (h p:ℝ)^2 := by
      simp only [pow_two]
      exact_mod_cast size p ok.1
    have d : dotR p X ≤ (h p:ℝ)*r :=
      Square11.projection _ _ _ _ _ _ hr (Nat.cast_nonneg _) w (hcov p (by simp))
    have e := ih ok.2 (fun i hi => hcov i (List.mem_cons_of_mem _ hi))
    rw [balR,sum,Nat.cast_add]
    linarith only [d,e]

theorem sound (l : List Nat) (g : Nat) (r : ℝ) (hr : 0 ≤ r)
    (ok : check l g = true) (inc : Incidence l r) : (21251650:ℝ)/100000000 < r := by
  obtain ⟨X,hx,hy,z⟩ := inc
  have k := charged l g ok
  have hc := estimate l g r hr k.1 X hx hy z
  rw [total l g ok X] at hc
  have t : (21251650:ℝ)*sum h l < 100000000*g := by exact_mod_cast k.2.2.1
  by_contra! bad
  nlinarith only [mul_le_mul_of_nonneg_right bad (Nat.cast_nonneg (α:=ℝ) (sum h l)),hc,t]

abbrev Records := List (List Nat × Nat)
def Pass (l : Records) : Prop := l.all (fun row => check row.1 row.2) = true
def Fits (l : Records) (r : ℝ) : Prop := ∃ row ∈ l, Incidence row.1 r
theorem ruledOut (l : Records) (h : Pass l) (r : ℝ) (hr : 0 ≤ r) (hfit : Fits l r) :
    (21251650:ℝ)/100000000 < r := by
  obtain ⟨row,hin,f⟩ := hfit
  exact sound _ row.2 _ hr (List.all_eq_true.mp h row hin) f
#print axioms sound
#print axioms ruledOut
end Packet

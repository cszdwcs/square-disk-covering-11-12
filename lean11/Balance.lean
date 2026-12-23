import Digits
namespace Packet
set_option maxHeartbeats 2000000
theorem charged (l : List Nat) (g : Nat) (ok : check l g = true) :
   (l.all valid = true) ∧ (4*sum h l+2*g < B) ∧
   21251650*sum h l < 100000000*g ∧ balZ g (pw 0) l = 0 := by
  unfold check at ok
  simp only [Bool.and_eq_true] at ok
  have s := Nat.le_of_ble_eq_true ok.1.1.2
  have t := Nat.le_of_ble_eq_true ok.1.2
  have eq := Nat.eq_of_beq_eq_true ok.2
  refine ⟨ok.1.1.1,s,t,?_⟩
  rw [identity,sub_eq_zero]
  exact_mod_cast eq
theorem cancel (l : List Nat) (g : Nat) (ok : check l g = true) (k : Nat) :
    balZ g (unitZ k) l = 0 := by
  obtain ⟨v,w,_,z⟩ := charged l g ok
  have step (i : Nat) (hi : balZ g (pw i) l = 0) :
      balZ g (unitZ i) l = 0 ∧ balZ g (pw (i+1)) l = 0 := by
    rw [recur] at hi
    have hx := abs_le.mp (unitBound l g i v)
    unfold B at hi w
    omega
  have zz : ∀ i, balZ g (pw i) l = 0 := by
    intro i
    induction i with
    | zero => exact z
    | succ j ih => exact (step j ih).2
  exact (step k (zz k)).1

noncomputable def dotR (p : Nat) (X : Nat → ℝ) : ℝ :=
  (va p:ℝ)*(X (x p)-X (u p)) + (vb p:ℝ)*(X (y p)-X (v p))
noncomputable def balR (g : Nat) (X : Nat → ℝ) : List Nat → ℝ
| [] => (g:ℝ)*(X 0-X 1)
| p::t => dotR p X + balR g X t
theorem addR (l : List Nat) (g : Nat) (X : Nat → ℝ) (a : ℝ) (Y : Nat → ℤ) :
    balR g (fun j => X j + a * Y j) l = balR g X l + a * (balZ g Y l:ℝ) := by
  induction l with
  | nil => simp [balR,balZ];ring
  | cons p t ih =>
    rw [balR,ih,balZ,balR]
    simp only [dotR,dotZ,Int.cast_add,Int.cast_mul,Int.cast_sub]
    ring
theorem truncated (l : List Nat) (g : Nat) (ok : check l g = true) (X : Nat → ℝ) (k : Nat) :
    balR g (fun j => if j<k then X j else 0) l = 0 := by
  induction k with
  | zero =>
    simp only [Nat.not_lt_zero,if_false]
    clear ok
    induction l with
    | nil => simp [balR]
    | cons p t ih => simp [balR,dotR,ih]
  | succ i ih =>
    have eq : (fun j => if j<i+1 then X j else 0) =
        fun j => (if j<i then X j else 0) + X i * (unitZ i j:ℝ) := by
      funext j
      by_cases h : j=i
      · subst j; simp [unitZ]
      · have e : j<i+1 ↔ j<i := by omega
        simp [unitZ,h,e]
    rw [eq,addR,ih,cancel l g ok]
    simp
theorem total (l : List Nat) (g : Nat) (ok : check l g = true) (X : Nat → ℝ) :
    balR g X l = 0 := by
  have e := truncated l g ok X 128
  convert e using 1
  clear e ok
  induction l with
  | nil => simp [balR]
  | cons p t ih =>
    have sx : x p < 128 := Nat.mod_lt _ (by decide)
    have sy : y p < 128 := Nat.mod_lt _ (by decide)
    have su : u p < 128 := Nat.mod_lt _ (by decide)
    have sv : v p < 128 := Nat.mod_lt _ (by decide)
    rw [balR,balR,ih]
    simp [dotR,sx,sy,su,sv]
#print axioms total
end Packet

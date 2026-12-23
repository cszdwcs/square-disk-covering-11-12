import Lower
import Packet
set_option maxHeartbeats 1500000
namespace Packet
def va (p : Nat) : ℤ := (a p : ℤ) - O
def vb (p : Nat) : ℤ := (b p : ℤ) - O
def dotZ (p : Nat) (X : Nat → ℤ) : ℤ :=
  va p*(X (x p)-X (u p)) + vb p*(X (y p)-X (v p))
def balZ (g : Nat) (X : Nat → ℤ) : List Nat → ℤ
| [] => (g:ℤ)*(X 0-X 1)
| p::t => dotZ p X + balZ g X t

def pw (k i : Nat) : ℤ := if i < k then 0 else (B:ℤ)^(i-k)
def unitZ (k i : Nat) : ℤ := if i=k then 1 else 0
theorem size (p : Nat) (w : valid p = true) :
    va p * va p + vb p * vb p ≤ (h p:ℤ)*(h p:ℤ) := by
  unfold valid at w
  have w' : a p*a p+b p*b p+2*O*O ≤ h p*h p+2*O*(a p+b p) := Nat.le_of_ble_eq_true w
  have t : (a p:ℤ)*a p+(b p:ℤ)*b p+2*O*O ≤ (h p:ℤ)*h p+2*O*(a p+b p) := by exact_mod_cast w'
  unfold va vb
  linarith
theorem identity (l : List Nat) (g : Nat) :
    balZ g (pw 0) l = ((sum lhs l : ℤ)+g) - ((sum rhs l : ℤ)+g*B) := by
  induction l with
  | nil => simp [balZ,sum,pw];ring
  | cons p t ih =>
    rw [balZ,ih]
    simp [dotZ,pw,va,vb,sum,lhs,rhs]
    ring
theorem unitBound (l : List Nat) (g k : Nat) (ok : l.all valid = true) :
    |balZ g (unitZ k) l| ≤ (4:ℤ)*sum h l+2*g := by
  have bound (i : Nat) : |unitZ k i| ≤ 1 := by unfold unitZ; split <;> norm_num
  have sub (i j : Nat) : |unitZ k i-unitZ k j| ≤ 2 := by
    linarith [abs_sub (unitZ k i) (unitZ k j),bound i,bound j]
  induction l with
  | nil =>
    simp only [balZ,sum,abs_mul,Int.natAbs_natCast,Int.abs_natCast]
    nlinarith [sub 0 1]
  | cons p t ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have w := size p ok.1
    have ha : |va p| ≤ (h p:ℤ) := by
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg (vb p),Int.natCast_nonneg (h p)]
    have hb : |vb p| ≤ (h p:ℤ) := by
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg (va p),Int.natCast_nonneg (h p)]
    rw [balZ,dotZ]
    refine le_trans (abs_add_le _ _) (le_trans (add_le_add (abs_add_le _ _) (ih ok.2)) ?_)
    rw [abs_mul,abs_mul,sum,Nat.cast_add]
    nlinarith [mul_le_mul ha (sub (x p) (u p)) (abs_nonneg _) (Int.natCast_nonneg _),
      mul_le_mul hb (sub (y p) (v p)) (abs_nonneg _) (Int.natCast_nonneg _)]
theorem digits (k i : Nat) : pw k i = unitZ k i + (B:ℤ)*pw (k+1) i := by
  rcases lt_trichotomy i k with h|h|h
  · simp [pw,unitZ,h,show i<k+1 by omega,ne_of_lt h]
  · subst i; simp [pw,unitZ]
  · have e : i-k = i-(k+1)+1 := by omega
    simp [pw,unitZ,not_lt.mpr h.le,show ¬i<k+1 by omega,ne_of_gt h,e,pow_succ,mul_comm]
theorem recur (l : List Nat) (g k : Nat) :
    balZ g (pw k) l = balZ g (unitZ k) l + (B:ℤ)*balZ g (pw (k+1)) l := by
  induction l with
  | nil => rw [balZ,balZ,balZ,digits k 0,digits k 1]; ring
  | cons p t ih =>
    rw [balZ,balZ,balZ,ih]
    unfold dotZ
    rw [digits k (x p),digits k (y p),digits k (u p),digits k (v p)]
    ring
end Packet

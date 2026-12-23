import DualExact
namespace Square11.Root
noncomputable section
set_option maxHeartbeats 10000000
def A (x : V) : Pt := (x 0,x 1)
def B (x : V) : Pt := (x 2,x 3)
def E (x : V) : Pt := (x 4,1/2)
def K : Pt := (1/2,1/2)
def S (x : V) : Pt := (x 5,0)
def T (x : V) : Pt := (0,x 6)
def P (x : V) : Pt := (x 7,x 8)
def M : Pt := (1/2,0)
def O : Pt := (0,0)
def H : Pt := (247/1000,322/1000)
def Vc : Pt := (1/2,301/1000)
def W : Pt := (331/1000,1/2)
def Y : Pt := (0,1/2)
theorem corner (x : V) (b : Near x) (h : RootEq x) : D O (A x) ≤ x 9 := by
  have f := h 0
  have g := h 1
  have u := h 10
  have v := h 12
  norm_num [sysF] at f g u v
  have e : (x 10+x 12)*((2*x 0-x 5)^2+(2*x 1-x 6)^2)=0 := by
    linear_combination (2*x 0-x 5)*f + (2*x 1-x 6)*g - (x 10-x 12)*u + (x 10-x 12)*v
  have w := (mul_eq_zero.mp e).resolve_left (add_pos (positive x b 10) (positive x b 12)).ne'
  have z : 2*x 0-x 5=0 := by nlinarith [sq_nonneg (2*x 1-x 6)]
  simp only [D,O,A];apply le_of_eq
  linear_combination u + x 5*z

theorem bdSq {u c : ℝ} (a : |u| ≤ c) : u^2 ≤ c^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (add_nonneg ((abs_nonneg _).trans a) (abs_nonneg u)),
    sq_abs u]

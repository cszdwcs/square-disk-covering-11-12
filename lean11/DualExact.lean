import Root18
import Exact
namespace Square11.Root
noncomputable section
set_option maxHeartbeats 18000000
def RootEq (x : V) := ∀ i, sysF x i = 0
def weight (x : V) (r : ℝ) : Stress :=
  ⟨(x 0-x 5)*x 10/r,(x 1)*x 10/r,x 10,
   (x 2-x 5)*x 11/r,(x 3)*x 11/r,x 11,
   (x 0)*x 12/r,(x 1-x 6)*x 12/r,x 12,
   (x 4)*x 13/r,(1/2-x 6)*x 13/r,x 13,
   (x 2-1/2)*x 14/r,(x 3)*x 14/r,x 14,
   (x 2-x 7)*x 15/r,(x 3-x 8)*x 15/r,x 15,
   (x 4-x 7)*x 16/r,(1/2-x 8)*x 16/r,x 16,
   (1/2-x 7)*x 17/r,(1/2-x 8)*x 17/r,x 17⟩

theorem positive (x : V) (b : Near x) (i : I) : 0 < x i := by
  have h := abs_le.mp (b i)
  have m : eps < z0 i := by fin_cases i <;> norm_num [z0,eps]
  linarith
theorem radius (x : V) (b : Near x) :
    ∃ r : ℝ, 0 < r ∧ r < 21251650/100000000 ∧ r^2=x 9 := by
  have h := abs_le.mp (b 9)
  norm_num [eps,z0] at h
  have a : ContinuousOn (fun r : ℝ => r^2) (Set.Icc (1/5) (2125164/10000000)) :=
    (continuous_id.pow 2).continuousOn
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc (by norm_num : (1:ℝ)/5 ≤ 2125164/10000000) a
    (show x 9 ∈ Set.Icc ((1/5:ℝ)^2) ((2125164/10000000:ℝ)^2) from ⟨by linarith,by linarith⟩)
  exact ⟨r,by linarith [hr.1],by linarith [hr.2],e⟩
theorem force {a b t r : ℝ} (hr : 0 < r) (eq : a^2+b^2 = r^2) :
    (a*t/r)^2+(b*t/r)^2 ≤ t^2 := by
  apply le_of_eq
  rw [div_pow,div_pow,←add_div,div_eq_iff (pow_ne_zero _ hr.ne')]
  linear_combination t^2*eq

theorem dualExact (x : V) (b : Near x) (h : RootEq x) (r : ℝ) (hr : 0 < r) (e : r^2=x 9) :
    (weight x r).Valid r := by
  have f0 := h 0
  norm_num [sysF] at f0
  have f1 := h 1
  norm_num [sysF] at f1
  have f2 := h 2
  norm_num [sysF] at f2
  have f3 := h 3
  norm_num [sysF] at f3
  have f4 := h 4
  norm_num [sysF] at f4
  have f5 := h 5
  norm_num [sysF] at f5
  have f6 := h 6
  norm_num [sysF] at f6
  have f7 := h 7
  norm_num [sysF] at f7
  have f8 := h 8
  norm_num [sysF] at f8
  have f9 := h 9
  norm_num [sysF] at f9
  have f10 := h 10
  norm_num [sysF] at f10
  have f11 := h 11
  norm_num [sysF] at f11
  have f12 := h 12
  norm_num [sysF] at f12
  have f13 := h 13
  norm_num [sysF] at f13
  have f14 := h 14
  norm_num [sysF] at f14
  have f15 := h 15
  norm_num [sysF] at f15
  have f16 := h 16
  norm_num [sysF] at f16
  have f17 := h 17
  norm_num [sysF] at f17
  have ident : (1/2-x 6)*x 13+(1/2-x 8)*x 16+(1/2-x 7)*x 17+(1/2-x 8)*x 17-(x 2-1/2)*x 14 = 2*x 9 := by
    linear_combination 2*x 10*f10 + 2*x 11*f11 + 2*x 12*f12 + 2*x 13*f13 + 2*x 14*f14 + 2*x 15*f15 + 2*x 16*f16 + 2*x 17*f17 - 2*x 9*f9 - x 0*f0 - x 1*f1 - x 2*f2 - x 3*f3 - x 4*f4 - x 5*f5 - x 6*f6 - x 7*f7 - x 8*f8
  unfold Stress.Valid
  simp only [weight]
  refine ⟨(positive x b 10).le,force hr ?_,(positive x b 11).le,force hr ?_,(positive x b 12).le,force hr ?_,(positive x b 13).le,force hr ?_,(positive x b 14).le,force hr ?_,(positive x b 15).le,force hr ?_,(positive x b 16).le,force hr ?_,(positive x b 17).le,force hr ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [f10,e]
  · linarith only [f11,e]
  · linarith only [f12,e]
  · linarith only [f13,e]
  · linarith only [f14,e]
  · linarith only [f15,e]
  · linarith only [f16,e]
  · linarith only [f17,e]
  · simp only [←add_div];apply div_eq_zero_iff.mpr;left;linarith only [f0]
  · simp only [←add_div];apply div_eq_zero_iff.mpr;left;linarith only [f1]
  · simp only [←add_div];apply div_eq_zero_iff.mpr;left;linarith only [f2]
  · simp only [←add_div];apply div_eq_zero_iff.mpr;left;linarith only [f3]
  · simp only [←add_div];apply div_eq_zero_iff.mpr;left;linarith only [f4]
  · simp only [←add_div];apply div_eq_zero_iff.mpr;left;linarith only [f5]
  · simp only [←add_div];apply div_eq_zero_iff.mpr;left;linarith only [f6]
  · simp only [←add_div];apply div_eq_zero_iff.mpr;left;linarith only [f7]
  · simp only [←add_div];apply div_eq_zero_iff.mpr;left;linarith only [f8]
  · linarith only [f9]
  · rw [←add_div,←add_div,←add_div,←sub_div,div_eq_iff hr.ne'];linarith only [ident,e]
#print axioms dualExact
end
end Square11.Root

import Flux
namespace Square11.Root
noncomputable section
open Classical
variable {p a b : Pt}
def high (p a : Pt) : ℝ := if up p a then 1 else 0
theorem horizontal (e : a.2=b.2) : flux p a b=0 := by
  have w : up p a ↔ up p b := by unfold up;rw [e]
  by_cases u : up p b <;> simp [flux,cut,w,u]
theorem cutL (l : 0 ≤ p.1) (x y : ℝ) : cut p (0,x) (0,y)=0 := by
  apply if_neg
  rintro ⟨u,v,t⟩
  have a : x ≤ p.2 := le_of_not_gt fun e => u (Or.inl e)
  have b : p.2 ≤ y := v.elim le_of_lt (fun w => w.1.le)
  have ne : x ≠ y := by rintro rfl;contradiction
  have e := sub_pos.mpr (lt_of_le_of_ne (a.trans b) ne)
  simp only [crosses,det] at t
  rcases t with m|⟨m,n⟩
  · nlinarith [mul_nonneg e.le l]
  · nlinarith [mul_pos e (lt_of_le_of_ne l (Ne.symm n))]
theorem cutR (l : p.1 ≤ 1/2) (x y : ℝ) (u : ¬up p (1/2,x)) (v : up p (1/2,y)) :
    crosses p (1/2,x) (1/2,y) := by
  have a : x ≤ p.2 := le_of_not_gt fun e => u (Or.inl e)
  have b : p.2 ≤ y := v.elim le_of_lt (fun w => w.1.le)
  have ne : x ≠ y := by rintro rfl;contradiction
  have e := sub_pos.mpr (lt_of_le_of_ne (a.trans b) ne)
  simp only [crosses,det]
  rcases l.eq_or_lt with t|t
  · right;constructor <;> rw [t] <;> ring_nf <;> norm_num
  · left;nlinarith [mul_pos e (sub_pos.mpr t)]
theorem rightFlux (l : p.1 ≤ 1/2) (x y : ℝ) :
    flux p (1/2,x) (1/2,y) = high p (1/2,y) - high p (1/2,x) := by
  by_cases u : up p (1/2,x) <;> by_cases v : up p (1/2,y)
  · simp [-one_div,flux,cut,high,u,v]
  · simp [-one_div,flux,cut,high,u,v,cutR l y x v u]
  · simp [-one_div,flux,cut,high,u,v,cutR l x y u v]
  · simp [-one_div,flux,cut,high,u,v]
theorem squareFlux (h : 0 ≤ p.1) (j : p.1 ≤ 1/2) (k : 0 ≤ p.2) (l : p.2 ≤ 1/2)
    (s t v w : ℝ) :
    flux p (0,0) (s,0) + flux p (s,0) (1/2,0) + flux p (1/2,0) (1/2,v) +
    flux p (1/2,v) (1/2,1/2) + flux p (1/2,1/2) (w,1/2) +
    flux p (w,1/2) (0,1/2) + flux p (0,1/2) (0,t) + flux p (0,t) (0,0) = 1 := by
  have bot : ¬up p (1/2,0) := by simp [up,not_lt.mpr k]
  have top : up p (1/2,1/2) := l.lt_or_eq.imp id (fun e => ⟨e,by norm_num⟩)
  rw [rightFlux j,rightFlux j,horizontal (a:=(0,0)) (b:=(s,0)) rfl,
    horizontal (a:=(s,0)) (b:=(1/2,0)) rfl,horizontal (a:=(1/2,1/2)) (b:=(w,1/2)) rfl,
    horizontal (a:=(w,1/2)) (b:=(0,1/2)) rfl]
  simp only [flux,cutL h,high,if_neg bot,if_pos top];ring
#print axioms squareFlux
end
end Square11.Root

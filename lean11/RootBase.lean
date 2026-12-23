import Cells
namespace Square11.Root
noncomputable section
abbrev I := Fin 18
abbrev V := I → ℝ
def eps : ℝ := 1/10^8
def Box (x : V) := ∀ i, |x i| ≤ eps
theorem epsPos : 0 < eps := by norm_num [eps]
theorem smallFixed (f : V → V) (self : ∀ x, Box x → Box (f x))
    (shrink : ∀ x y, Box x → Box y → dist (f x) (f y) ≤ dist x y/2) :
    ∃ x, Box x ∧ f x=x := by
  let C : Set V := Set.univ.pi (fun _ => Set.Icc (-eps) eps)
  have compact : IsCompact C := isCompact_univ_pi (fun _ => isCompact_Icc)
  have mem (x : V) : x ∈ C ↔ Box x := by
    simp [C,Set.mem_pi,Box,abs_le]
    exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩
  have ne : C.Nonempty := ⟨fun _ => 0,(mem _).mpr (fun _ => by simpa using epsPos.le)⟩
  have cont : ContinuousOn (fun x => dist (f x) x) C := by
    rw [Metric.continuousOn_iff]
    intro x hx e he
    refine ⟨e/2,by linarith,?_⟩
    intro y hy lt
    rw [Real.dist_eq,abs_lt]
    have a := shrink y x ((mem _).mp hy) ((mem _).mp hx)
    have b := dist_triangle (f y) (f x) y
    have c := dist_triangle (f x) x y
    have d := dist_triangle (f x) (f y) x
    have g := dist_triangle (f y) y x
    rw [dist_comm x y] at c
    rw [dist_comm (f x) (f y)] at d
    constructor <;> linarith
  obtain ⟨x,h,m⟩ := compact.exists_isMinOn ne cont
  have a := (mem x).mp h
  have b := self x a
  have l : dist (f x) x ≤ dist (f (f x)) (f x) := m ((mem _).mpr b)
  exact ⟨x,a,dist_eq_zero.mp (by linarith [shrink _ _ b a,dist_nonneg (x:=f x) (y:=x)])⟩

def Small (x y d c : ℝ) := |x| ≤ c*eps ∧ |y| ≤ c*eps ∧ |x-y| ≤ c*d
def Quad (x y d c : ℝ) := |x| ≤ c*eps*eps ∧ |x-y| ≤ 2*c*eps*d
variable {x y z w d c k : ℝ}
theorem coord {u v : V} (a : Box u) (b : Box v) (i : I) :
    Small (u i) (v i) (dist u v) 1 := by
  simpa [Small,Real.dist_eq] using And.intro (a i) (And.intro (b i) (dist_le_pi_dist u v i))
theorem dif (a : Small x y d c) (b : Small z w d k) :
    Small (x-z) (y-w) d (c+k) := by
  obtain ⟨p,q,r⟩ := a
  obtain ⟨u,v,h⟩ := b
  unfold Small
  rw [show x-z-(y-w) = x-y-(z-w) by ring]
  exact ⟨by linarith [abs_sub x z],by linarith [abs_sub y w],by linarith [abs_sub (x-y) (z-w)]⟩
theorem prod (a : Small x y d c) (b : Small z w d k) :
    Quad (x*z) (y*w) d (c*k) := by
  obtain ⟨p,q,r⟩ := a
  obtain ⟨u,v,h⟩ := b
  constructor
  · rw [abs_mul]
    nlinarith [mul_le_mul p u (abs_nonneg _) ((abs_nonneg _).trans p)]
  · rw [show x*z-y*w=x*(z-w)+(x-y)*w by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_mul]
    linarith [mul_le_mul p h (abs_nonneg _) ((abs_nonneg _).trans p),
      mul_le_mul r v (abs_nonneg _) ((abs_nonneg _).trans r)]
theorem qa (a : Quad x y d c) (b : Quad z w d k) : Quad (x+z) (y+w) d (c+k) := by
  obtain ⟨p,q⟩ := a;obtain ⟨u,v⟩ := b
  unfold Quad
  rw [show x+z-(y+w)=x-y+(z-w) by ring]
  exact ⟨by linarith [abs_add_le x z],by linarith [abs_add_le (x-y) (z-w)]⟩
theorem qn (a : Quad x y d c) : Quad (-x) (-y) d c := by
  unfold Quad;rw [show -x- -y = -(x-y) by ring,abs_neg,abs_neg];exact a
theorem qtwo (a : Quad x y d c) : Quad (2*x) (2*y) d (c+c) := by
  simpa only [two_mul] using qa a a
theorem qzero : Quad 0 0 d 0 := by simp [Quad]
theorem qbound (a : Quad x y d c) (b : c ≤ 20) (hd : 0 ≤ d) :
    |x| ≤ 20*eps*eps ∧ |x-y| ≤ 40*eps*d := by
  obtain ⟨p,q⟩ := a
  have := epsPos
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_right b (sq_nonneg eps)],
    by linarith [mul_le_mul_of_nonneg_right b (mul_nonneg this.le hd)]⟩
end
end Square11.Root

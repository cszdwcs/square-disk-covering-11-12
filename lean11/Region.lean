import Points
import Outer
namespace Square11.Root
noncomputable section
set_option maxHeartbeats 12000000
theorem quarterExact (x : V) (b : Near x) (h : RootEq x)
    (p : Pt) (a0 : 0 ≤ p.1) (a1 : p.1 ≤ 1/2) (a2 : 0 ≤ p.2) (a3 : p.2 ≤ 1/2) :
    D p (A x) ≤ x 9 ∨ D p (B x) ≤ x 9 ∨ D p (E x) ≤ x 9 ∨ D p K ≤ x 9 := by
  by_contra! bad
  obtain ⟨badA,badB,badE,badK⟩ := bad
  have m0 := abs_le.mp (b 0)
  norm_num [z0,eps] at m0
  have m1 := abs_le.mp (b 1)
  norm_num [z0,eps] at m1
  have m2 := abs_le.mp (b 2)
  norm_num [z0,eps] at m2
  have m3 := abs_le.mp (b 3)
  norm_num [z0,eps] at m3
  have m4 := abs_le.mp (b 4)
  norm_num [z0,eps] at m4
  have m9 := abs_le.mp (b 9)
  norm_num [z0,eps] at m9
  have dAO : D O (A x) ≤ x 9 := by
    exact corner x b h
  have dAS : D (S x) (A x) ≤ x 9 := by
    have u := h 10
    norm_num [sysF,D,S,A] at u ⊢
    linarith only [u]
  have dAH : D H (A x) ≤ x 9 := by
    simp only [D,H,A]
    have v0 : |(247/1000:ℝ)-x 0| ≤ 136712/1000000 := by rw [abs_le];constructor <;> linarith only [m0]
    have v1 : |(322/1000:ℝ)-x 1| ≤ 140344/1000000 := by rw [abs_le];constructor <;> linarith only [m1]
    linarith only [bdSq v0,bdSq v1,m9]
  have dAT : D (T x) (A x) ≤ x 9 := by
    have u := h 12
    norm_num [sysF,D,T,A] at u ⊢
    linarith only [u]
  have vAOS := diskFlux badA dAO dAS
  have vASH := diskFlux badA dAS dAH
  have vAHT := diskFlux badA dAH dAT
  have vATO := diskFlux badA dAT dAO
  have dBS : D (S x) (B x) ≤ x 9 := by
    have u := h 11
    norm_num [sysF,D,S,B] at u ⊢
    linarith only [u]
  have dBM : D M (B x) ≤ x 9 := by
    have u := h 14
    norm_num [sysF,D,M,B] at u ⊢
    linarith only [u]
  have dBV : D Vc (B x) ≤ x 9 := by
    simp only [D,Vc,B]
    have v0 : |(500/1000:ℝ)-x 2| ≤ 139712/1000000 := by rw [abs_le];constructor <;> linarith only [m2]
    have v1 : |(301/1000:ℝ)-x 3| ≤ 140864/1000000 := by rw [abs_le];constructor <;> linarith only [m3]
    linarith only [bdSq v0,bdSq v1,m9]
  have dBP : D (P x) (B x) ≤ x 9 := by
    have u := h 15
    norm_num [sysF,D,P,B] at u ⊢
    linarith only [u]
  have dBH : D H (B x) ≤ x 9 := by
    simp only [D,H,B]
    have v0 : |(247/1000:ℝ)-x 2| ≤ 113291/1000000 := by rw [abs_le];constructor <;> linarith only [m2]
    have v1 : |(322/1000:ℝ)-x 3| ≤ 161864/1000000 := by rw [abs_le];constructor <;> linarith only [m3]
    linarith only [bdSq v0,bdSq v1,m9]
  have vBSM := diskFlux badB dBS dBM
  have vBMV := diskFlux badB dBM dBV
  have vBVP := diskFlux badB dBV dBP
  have vBPH := diskFlux badB dBP dBH
  have vBHS := diskFlux badB dBH dBS
  have dET : D (T x) (E x) ≤ x 9 := by
    have u := h 13
    norm_num [sysF,D,T,E] at u ⊢
    linarith only [u]
  have dEH : D H (E x) ≤ x 9 := by
    simp only [D,H,E]
    have v0 : |(247/1000:ℝ)-x 4| ≤ 84274/1000000 := by rw [abs_le];constructor <;> linarith only [m4]
    have v1 : |(322/1000:ℝ)-(1/2)| ≤ 178002/1000000 := by rw [abs_le];constructor <;> linarith only []
    linarith only [bdSq v0,bdSq v1,m9]
  have dEP : D (P x) (E x) ≤ x 9 := by
    have u := h 16
    norm_num [sysF,D,P,E] at u ⊢
    linarith only [u]
  have dEW : D W (E x) ≤ x 9 := by
    simp only [D,W,E]
    have v0 : |(331/1000:ℝ)-x 4| ≤ 168274/1000000 := by rw [abs_le];constructor <;> linarith only [m4]
    have v1 : |(500/1000:ℝ)-(1/2)| ≤ 2/1000000 := by rw [abs_le];constructor <;> linarith only []
    linarith only [bdSq v0,bdSq v1,m9]
  have dEY : D Y (E x) ≤ x 9 := by
    simp only [D,Y,E]
    have v0 : |(0/1000:ℝ)-x 4| ≤ 162729/1000000 := by rw [abs_le];constructor <;> linarith only [m4]
    have v1 : |(500/1000:ℝ)-(1/2)| ≤ 2/1000000 := by rw [abs_le];constructor <;> linarith only []
    linarith only [bdSq v0,bdSq v1,m9]
  have vETH := diskFlux badE dET dEH
  have vEHP := diskFlux badE dEH dEP
  have vEPW := diskFlux badE dEP dEW
  have vEWY := diskFlux badE dEW dEY
  have vEYT := diskFlux badE dEY dET
  have dKP : D (P x) K ≤ x 9 := by
    have u := h 17
    norm_num [sysF,D,P,K] at u ⊢
    linarith only [u]
  have dKV : D Vc K ≤ x 9 := by
    simp only [D,Vc,K]
    have v0 : |(500/1000:ℝ)-(1/2)| ≤ 2/1000000 := by rw [abs_le];constructor <;> linarith only []
    have v1 : |(301/1000:ℝ)-(1/2)| ≤ 199002/1000000 := by rw [abs_le];constructor <;> linarith only []
    linarith only [bdSq v0,bdSq v1,m9]
  have dKK : D K K ≤ x 9 := by
    simp only [D,K]
    have v0 : |(500/1000:ℝ)-(1/2)| ≤ 2/1000000 := by rw [abs_le];constructor <;> linarith only []
    have v1 : |(500/1000:ℝ)-(1/2)| ≤ 2/1000000 := by rw [abs_le];constructor <;> linarith only []
    linarith only [bdSq v0,bdSq v1,m9]
  have dKW : D W K ≤ x 9 := by
    simp only [D,W,K]
    have v0 : |(331/1000:ℝ)-(1/2)| ≤ 169002/1000000 := by rw [abs_le];constructor <;> linarith only []
    have v1 : |(500/1000:ℝ)-(1/2)| ≤ 2/1000000 := by rw [abs_le];constructor <;> linarith only []
    linarith only [bdSq v0,bdSq v1,m9]
  have vKPV := diskFlux badK dKP dKV
  have vKVK := diskFlux badK dKV dKK
  have vKKW := diskFlux badK dKK dKW
  have vKWP := diskFlux badK dKW dKP
  have outer : flux p O (S x) + flux p (S x) M + flux p M Vc + flux p Vc K + flux p K W + flux p W Y + flux p Y (T x) + flux p (T x) O = 1 := squareFlux a0 a1 a2 a3 (x 5) (x 6) (301/1000) (331/1000)
  unfold flux at outer vAOS vASH vAHT vATO vBSM vBMV vBVP vBPH vBHS vETH vEHP vEPW vEWY vEYT vKPV vKVK vKKW vKWP
  linarith only [outer,vAOS,vASH,vAHT,vATO,vBSM,vBMV,vBVP,vBPH,vBHS,vETH,vEHP,vEPW,vEWY,vEYT,vKPV,vKVK,vKKW,vKWP]
#print axioms quarterExact
end
end Square11.Root

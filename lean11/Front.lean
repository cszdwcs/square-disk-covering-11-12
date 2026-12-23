import Width
namespace Square11.Geometry
set_option maxHeartbeats 1400000
structure Front (c : Config) (t : ℝ) (S : Finset Idx) : Prop where
  bottom : 0 ≤ t
  top : t ≤ 1
  live : ∀ i ∈ S, Alive c i t
  wide : ∀ i, Wide c i t → i ∈ S
variable {c : Config} {t : ℝ} {S : Finset Idx}
theorem Front.covers (f : Front c t S) (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1) :
    ∃ i ∈ S, Cell c i (x,t) := by
  classical
  by_contra! bad
  let flat (i : Idx) := {a : ℝ | i ∉ S ∧ Cell c i (a,t)}
  have finite (i : Idx) : (flat i).Finite := by
    apply Set.Subsingleton.finite
    rintro a ⟨na,ha⟩ b ⟨nb,hb⟩
    rcases lt_trichotomy a b with k|k|k
    · exact (na (f.wide i ⟨a,b,k,ha,hb⟩)).elim
    · exact k
    · exact (nb (f.wide i ⟨b,a,k,hb,ha⟩)).elim
  let F (i : Idx) := if i ∈ S then {z : ℝ | Cell c i (z,t)} else ∅
  have closed : IsClosed (⋃ i, F i) := by
    apply isClosed_iUnion_of_finite
    intro i;unfold F;split
    · exact (compactCell c i).isClosed.preimage
        (show Continuous (fun z : ℝ => (z,t)) from continuous_id.prodMk continuous_const)
    · exact isClosed_empty
  have notin : x ∈ (⋃ i, F i)ᶜ := by
    intro w
    obtain ⟨i,k⟩ := Set.mem_iUnion.mp w
    unfold F at k
    split at k
    · exact bad i (by assumption) k
    · exact k
  obtain ⟨e,he,g⟩ := Metric.isOpen_iff.mp closed.isOpen_compl x notin
  obtain ⟨y,u,v,d,n⟩ := near (Set.finite_iUnion finite) hx hy he
  obtain ⟨i,hi⟩ := nearest c (y,t) ⟨u.le,v.le,f.bottom,f.top⟩
  have m : i ∈ S := by
    by_contra l
    exact n (Set.mem_iUnion.mpr ⟨i,l,hi⟩)
  exact g (show y ∈ Metric.ball x e by rwa [Metric.mem_ball,Real.dist_eq])
    (Set.mem_iUnion.mpr ⟨i,by simp [F,m,hi]⟩)

def Before (c : Config) (i j : Idx) := (c i).1 < (c j).1
def Next (c : Config) (S : Finset Idx) (i j : Idx) :=
  i ∈ S ∧ j ∈ S ∧ Before c i j ∧ ∀ k ∈ S, Before c i k → Before c k j → False
def First (c : Config) (S : Finset Idx) (i : Idx) :=
  i ∈ S ∧ ∀ k ∈ S, ¬ Before c k i
def Last (c : Config) (S : Finset Idx) (i : Idx) :=
  i ∈ S ∧ ∀ k ∈ S, ¬ Before c i k

theorem same {i j : Idx} {p : Pt} (h : Cell c i p) (e : D p (c i)=D p (c j)) :
    Cell c j p := ⟨h.1, fun k => e.ge.trans (h.2 k)⟩

theorem Front.left (f : Front c t S) (cl : Clean c 11) {i} (hi : First c S i) :
    Cell c i (0,t) := by
  obtain ⟨j,hj,w⟩ := f.covers 0 le_rfl (by norm_num)
  by_cases e : i=j
  · rwa [e]
  have l := lt_of_le_of_ne (le_of_not_gt (hi.2 j hj)) (xinj cl e)
  obtain ⟨x,a⟩ := f.live _ hi.1
  have r : x=0 := le_antisymm (ordered a w l) a.1.1
  rwa [←r]
theorem Front.right (f : Front c t S) (cl : Clean c 11) {i} (hi : Last c S i) :
    Cell c i (1,t) := by
  obtain ⟨j,hj,w⟩ := f.covers 1 (by norm_num) le_rfl
  by_cases e : j=i
  · rwa [←e]
  have l := lt_of_le_of_ne (le_of_not_gt (hi.2 j hj)) (xinj cl e)
  obtain ⟨x,a⟩ := f.live _ hi.1
  have r : x=1 := le_antisymm a.1.2.1 (ordered w a l)
  rwa [←r]
theorem Front.adj (f : Front c t S) (cl : Clean c 11) {i j} (h : Next c S i j) :
    ∃ x, Cell c i (x,t) ∧ Cell c j (x,t) := by
  obtain ⟨a,u⟩ := f.live _ h.1
  obtain ⟨b,v⟩ := f.live _ h.2.1
  have ab := ordered u v h.2.2.1
  let d := fun x : ℝ => D (x,t) (c i) - D (x,t) (c j)
  have ray : Continuous (fun x : ℝ => (x,t)) := continuous_id.prodMk continuous_const
  have ct : Continuous d := ((CD _).comp ray).sub ((CD _).comp ray)
  obtain ⟨z,⟨az,zb⟩,e⟩ := intermediate_value_Icc ab ct.continuousOn
    (show (0:ℝ) ∈ Set.Icc (d a) (d b) from ⟨sub_nonpos.mpr (u.2 j),sub_nonneg.mpr (v.2 i)⟩)
  have eq : D (z,t) (c i)=D (z,t) (c j) := sub_eq_zero.mp e
  obtain ⟨k,hk,g⟩ := f.covers z (le_trans u.1.1 az) (le_trans zb v.1.2.1)
  by_cases ha : Cell c i (z,t)
  · exact ⟨z,ha,same ha eq⟩
  have n : ¬Cell c j (z,t) := fun q => ha (same q eq.symm)
  have i1 : Before c i k := by
    apply lt_of_le_of_ne _ (xinj cl (show i ≠ k by rintro rfl; contradiction))
    by_contra! l
    exact ha (by rwa [le_antisymm (ordered g u l) az])
  have i2 : Before c k j := by
    apply lt_of_le_of_ne _ (xinj cl (show k ≠ j by rintro rfl; contradiction))
    by_contra! l
    exact n (by rwa [le_antisymm zb (ordered v g l)])
  exact (h.2.2.2 k hk i1 i2).elim
#print axioms Front.adj
end Square11.Geometry

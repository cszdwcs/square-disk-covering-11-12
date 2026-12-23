import Perturb
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
namespace Square11.Geometry
set_option maxHeartbeats 1000000
def Cell (c : Config) (i : Idx) (p : Pt) := Q p ∧ ∀ j, D p (c i) ≤ D p (c j)
def Alive (c : Config) (i : Idx) (t : ℝ) := ∃ x, Cell c i (x,t)
def Wide (c : Config) (i : Idx) (t : ℝ) := ∃ x y : ℝ, x<y ∧ Cell c i (x,t) ∧ Cell c i (y,t)
theorem owns {c : Config} {i : Idx} {p : Pt} {r : ℝ}
    (cv : Cover c r) (a : Cell c i p) : D p (c i) ≤ r^2 := by
  obtain ⟨j,h⟩ := cv.2 p a.1
  exact (a.2 j).trans h

theorem selfCell {c : Config} (h : Clean c 11) (i : Idx) : Cell c i (c i) := by
  obtain ⟨a,b,d,e⟩ := h.int i i.isLt
  exact ⟨⟨a.le,b.le,d.le,e.le⟩,fun j => by simp only [D,sub_self]; nlinarith [sq_nonneg ((c i).1-(c j).1),sq_nonneg ((c i).2-(c j).2)]⟩

theorem CD (p : Pt) : Continuous (fun q => D q p) :=
  ((continuous_fst.sub continuous_const).pow 2).add ((continuous_snd.sub continuous_const).pow 2)
theorem compactCell (c : Config) (i : Idx) : IsCompact {p | Cell c i p} := by
  have e : {p | Cell c i p} = (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) ∩
     ⋂ j, {p | D p (c i) ≤ D p (c j)} := by ext p; simp only [Cell,Q,Set.mem_inter_iff,Set.mem_prod,Set.mem_Icc,Set.mem_iInter,Set.mem_setOf_eq,and_assoc]
  rw [e]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_iInter (fun j => isClosed_le (CD _) (CD _)))

theorem coordMix {p q a : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    0 ≤ (1-a)*p+a*q ∧ (1-a)*p+a*q ≤ 1 := by
  constructor
  · exact add_nonneg (mul_nonneg (by linarith) hp) (mul_nonneg ha hq)
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hp')]

def mix (p q : Pt) (a : ℝ) : Pt :=
  ((1-a)*p.1+a*q.1,(1-a)*p.2+a*q.2)
theorem segment {c : Config} {i : Idx} {p q : Pt} (hp : Cell c i p)
    (hq : Cell c i q) {a : ℝ} (h : 0 ≤ a) (h' : a ≤ 1) : Cell c i (mix p q a) := by
  obtain ⟨⟨px,xx,py,yy⟩,u⟩ := hp
  obtain ⟨⟨qx,rx,qy,ry⟩,v⟩ := hq
  obtain ⟨l,r⟩ := coordMix px xx qx rx h h'
  obtain ⟨b,t⟩ := coordMix py yy qy ry h h'
  refine ⟨⟨l,r,b,t⟩,fun j => ?_⟩
  have p1 := mul_le_mul_of_nonneg_left (u j) (sub_nonneg.mpr h')
  have p2 := mul_le_mul_of_nonneg_left (v j) h
  simp only [mix,D] at p1 p2 ⊢
  linarith only [p1,p2]

theorem interval {c : Config} {i : Idx} {x y t : ℝ} (l : Alive c i x)
    (r : Alive c i y) (hx : x ≤ t) (hy : t ≤ y) : Alive c i t := by
  rcases eq_or_lt_of_le (hx.trans hy) with eq|lt
  · rwa [show t=x by linarith]
  obtain ⟨p,hp⟩ := l
  obtain ⟨q,hq⟩ := r
  have v : 0 < y-x := by linarith
  have z := segment hp hq (div_nonneg (sub_nonneg.mpr hx) v.le)
    ((div_le_one v).mpr (by linarith))
  have e : (1-(t-x)/(y-x))*x+(t-x)/(y-x)*y=t := by
    have k := div_mul_cancel₀ (t-x) v.ne'
    linarith only [k]
  unfold mix at z
  simp only [e] at z
  exact ⟨_,z⟩

structure Life (c : Config) where
  start : Idx → ℝ
  stop : Idx → ℝ
  valid : ∀ i, 0 ≤ start i ∧ start i ≤ stop i ∧ stop i ≤ 1
  alive : ∀ i t, Alive c i t ↔ start i ≤ t ∧ t ≤ stop i

theorem lifetimes {c : Config} (h : Clean c 11) : Nonempty (Life c) := by
  have ne (i : Idx) : {p | Cell c i p}.Nonempty := ⟨_,selfCell h i⟩
  choose lo hlo hmin using fun i => (compactCell c i).exists_isMinOn (ne i) continuous_snd.continuousOn
  choose hi hhi hmax using fun i => (compactCell c i).exists_isMaxOn (ne i) continuous_snd.continuousOn
  refine ⟨⟨fun i => (lo i).2,fun i => (hi i).2,?_,?_⟩⟩
  · intro i
    exact ⟨(hlo i).1.2.2.1,hmin i (hhi i),(hhi i).1.2.2.2⟩
  · intro i t
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨hmin i (show (x,t) ∈ _ from hx),hmax i (show (x,t) ∈ _ from hx)⟩
    · rintro ⟨a,b⟩
      exact interval ⟨(lo i).1,hlo i⟩ ⟨(hi i).1,hhi i⟩ a b

theorem xinj {c : Config} (cl : Clean c 11) {i j : Idx} (ne : i ≠ j) : (c i).1 ≠ (c j).1 := by
  rcases lt_or_gt_of_ne ne with e|e
  · exact (cl.pair i j e j.isLt).1
  · exact (cl.pair j i e i.isLt).1.symm

theorem ordered {c : Config} {i j : Idx} {x y t : ℝ} (a : Cell c i (x,t))
    (b : Cell c j (y,t)) (lt : (c i).1 < (c j).1) : x ≤ y := by
  have u := a.2 j
  have v := b.2 i
  simp only [D] at u v
  by_contra! k
  linarith only [u,v,mul_pos (sub_pos.mpr k) (sub_pos.mpr lt)]
#print axioms lifetimes
#print axioms ordered
end Square11.Geometry

import Sweep
namespace Square11.Geometry
set_option maxHeartbeats 1500000
abbrev Vtx := Sum Idx (Fin 4)
def site (i : Idx) : Vtx := .inl i
def wall (i : Fin 4) : Vtx := .inr i
def OnSide (i : Fin 4) (p : Pt) : Prop :=
  match i.val with
  | 0 => p.1 = 0
  | 1 => p.2 = 0
  | 2 => p.1 = 1
  | _ => p.2 = 1

def Touch (c : Config) (v : Vtx) (p : Pt) : Prop :=
  match v with
  | .inl i => Cell c i p
  | .inr j => Q p ∧ OnSide j p

def West (B : Idx → Idx → Prop) (u : Vtx) (k : Idx) : Prop :=
  match u with
  | .inl i => B i k
  | .inr j => j=0
def East (B : Idx → Idx → Prop) (k : Idx) (v : Vtx) : Prop :=
  match v with
  | .inl i => B k i
  | .inr j => j=2

variable {c : Config} {i j k : Idx} {u v : Vtx} {p q : Pt}
theorem touchQ (hp : Touch c u p) : Q p := by cases u <;> exact hp.1
theorem touchSeg (a : Touch c u p) (b : Touch c u q) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Touch c u (mix p q t) := by
  cases u with
  | inl i => exact segment a b ht ht'
  | inr j =>
    obtain ⟨⟨px,xx,py,yy⟩,ha⟩ := a
    obtain ⟨⟨qx,rx,qy,ry⟩,hb⟩ := b
    obtain ⟨l,r⟩ := coordMix px xx qx rx ht ht'
    obtain ⟨lo,hi⟩ := coordMix py yy qy ry ht ht'
    refine ⟨⟨l,r,lo,hi⟩,?_⟩
    fin_cases j <;> simp [OnSide,mix] at ha hb ⊢ <;> rw [ha,hb] <;> ring

theorem westBound (cl : Clean c 11) (a : Touch c u p) (w : West (Before c) u k)
    (h : p.2 = (c k).2) : p.1 ≤ (c k).1 := by
  cases u with
  | inl i =>
    have t : Cell c i (p.1,(c k).2) := by rw [← h];exact a
    exact ordered t (selfCell cl k) w
  | inr l =>
    change l=0 at w;subst l
    have t : p.1=0 := a.2
    rw [t];exact (cl.int k k.isLt).1.le

theorem eastBound (cl : Clean c 11) (a : Touch c v p) (w : East (Before c) k v)
    (h : p.2 = (c k).2) : (c k).1 ≤ p.1 := by
  cases v with
  | inl i =>
    have t : Cell c i (p.1,(c k).2) := by rw [← h];exact a
    exact ordered (selfCell cl k) t w
  | inr l =>
    change l=2 at w;subst l
    have t : p.1=1 := a.2
    rw [t];exact (cl.int k k.isLt).2.1.le

theorem heightGap (cl : Clean c 11) (a : Touch c u p) (b : Touch c v p)
    (w : West (Before c) u k) (e : East (Before c) k v) :
    p.2 ≠ (c k).2 := by
  intro h
  have xp := le_antisymm (westBound cl a w h) (eastBound cl b e h)
  have eq : p=c k := Prod.ext xp h
  cases u with
  | inr l =>
    change l=0 at w;subst l
    have q : p.1=0 := a.2
    exact (cl.int k k.isLt).1.ne (q.symm.trans xp)
  | inl i =>
    have t : D p (c i) ≤ D p (c k) := a.2 k
    rw [eq] at t
    have hx : (c i).1 < (c k).1 := w
    simp only [D,sub_self] at t
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hx.ne'),sq_nonneg ((c k).2-(c i).2)]

def Below (c : Config) (u v : Vtx) (k : Idx) : Prop :=
  ∃ p, Touch c u p ∧ Touch c v p ∧ p.2 < (c k).2
theorem sameSide (cl : Clean c 11) (w : West (Before c) u k) (e : East (Before c) k v)
    (h : Below c u v k) (a : Touch c u q) (b : Touch c v q) :
    q.2 < (c k).2 := by
  obtain ⟨p,hp,gp,l⟩ := h
  by_contra! r
  have z : 0 < q.2-p.2 := by linarith
  have l0 := div_nonneg (sub_nonneg.mpr l.le) z.le
  have l1 := (div_le_one z).mpr (show (c k).2-p.2 ≤ q.2-p.2 by linarith)
  apply heightGap cl (touchSeg hp a l0 l1) (touchSeg gp b l0 l1) w e
  simp only [mix]
  linarith only [div_mul_cancel₀ ((c k).2-p.2) z.ne']

theorem noReturn (cl : Clean c 11) {l : Life c} {t : ℝ} {A Dd : State}
    (state : Slice l t A Dd) (a : Touch c u (p.1,t)) (b : Touch c v (p.1,t))
    (w : West (Before c) u k) (e : East (Before c) k v) (absent : k ∉ A \ Dd) :
    Below c u v k ↔ k ∉ A := by
  have h := thinEnds cl l (someWide cl k)
  have vk := cl.int k k.isLt
  constructor
  · intro low born
    have t1 : t < (c k).2 := sameSide cl w e low a b
    have gone : k ∈ Dd := by
      by_contra z
      exact absent (Finset.mem_sdiff.mpr ⟨born,z⟩)
    exact (not_lt_of_ge (state.gone k gone).1) (t1.trans (h.2 vk.2.2.2))
  · intro z
    exact ⟨(p.1,t),a,b,lt_of_le_of_lt (state.wait k z).1 (h.1 vk.2.2.1)⟩
#print axioms noReturn
end Square11.Geometry

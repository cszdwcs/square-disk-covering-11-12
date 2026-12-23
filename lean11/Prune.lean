import Legal
namespace Square11.Geometry
namespace Scan

variable {g : Diagram} {i j k : Idx} {a z : Vtx} {S : State}

structure Order (g : Diagram) : Prop where
  ir : ∀ i, ¬g.lt i i
  total : ∀ i j, i ≠ j → g.lt i j ∨ g.lt j i
  trans : ∀ i j k, g.lt i j → g.lt j k → g.lt i k
theorem order (h : Legal g) : Order g :=
  ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
theorem sym (h : Legal g) {x y} (m : g.link x y) : g.link y x :=
  h.2.2.2.2.2.2.2.1 _ _ m
theorem links (h : Legal g) {x y z} (m : g.face x y z) :
    g.link x y ∧ g.link y z ∧ g.link x z := h.2.2.2.2.2.1 x y z m

theorem Order.asym (o : Order g) (l : g.lt i j) : ¬ g.lt j i :=
  fun r => o.ir i (o.trans i j i l r)
theorem Order.ne (o : Order g) (l : g.lt i j) : i ≠ j := by
  rintro rfl;exact o.ir i l

def Between (g : Diagram) (a z : Vtx) (i : Idx) := West g.lt a i ∧ East g.lt i z
def HasEnds (S : State) (a : Vtx) : Prop := match a with
  | .inr _ => True
  | .inl i => i ∈ S

theorem leftEnd (h : Edge g S a z) : HasEnds S a := by
  cases a <;> cases z
  · exact h.1
  · exact h.2.1
  · trivial
  · exact False.elim h
theorem rightEnd (h : Edge g S a z) : HasEnds S z := by
  cases a <;> cases z
  · exact h.2.1
  · trivial
  · exact h.2.1
  · exact False.elim h

theorem clear (e : Edge g S a z) (b : Between g a z i) : i ∉ S := by
  intro m
  cases a <;> cases z
  · exact e.2.2.2 _ m b.1 b.2
  · exact e.2.2 _ m b.1
  · exact e.2.2 _ m b.2
  · exact e

theorem rebuild {S' : State} (e : Edge g S a z)
    (ha : HasEnds S' a) (hz : HasEnds S' z)
    (gap : ∀ i ∈ S', ¬ Between g a z i) : Edge g S' a z := by
  cases a <;> cases z
  · exact ⟨ha,hz,e.2.2.1,fun i m x y => gap i m ⟨x,y⟩⟩
  · exact ⟨e.1,ha,fun i m x => gap i m ⟨x,e.1⟩⟩
  · exact ⟨e.1,hz,fun i m x => gap i m ⟨e.1,x⟩⟩
  · exact False.elim e

structure St where
 b : State
 d : State
def St.live (s : St) := s.b \ s.d
def St.atMost (s t : St) := s.b ⊆ t.b ∧ s.d ⊆ t.d
theorem refl (s : St) : s.atMost s := ⟨Finset.Subset.refl _,Finset.Subset.refl _⟩
theorem trans {s t u : St} (h : s.atMost t) (k : t.atMost u) : s.atMost u :=
  ⟨h.1.trans k.1,h.2.trans k.2⟩
variable {s t u : St}
theorem liveInterval (st : s.atMost t) (tu : t.atMost u) (h : i ∈ s.live) (k : i ∈ u.live) :
    i ∈ t.live := Finset.mem_sdiff.mpr
      ⟨st.1 (Finset.mem_sdiff.mp h).1,fun e => (Finset.mem_sdiff.mp k).2 (tu.2 e)⟩
theorem endInterval (st : s.atMost t) (tu : t.atMost u)
    (h : HasEnds s.live a) (k : HasEnds u.live a) : HasEnds t.live a := by
  cases a
  · exact liveInterval st tu h k
  · trivial

-- Two appearances force the edge throughout the intervening walk.
theorem edgeInterval (bs : Bar g s.b s.d) (bu : Bar g u.b u.d)
    (st : s.atMost t) (tu : t.atMost u)
    (l : Edge g s.live a z) (r : Edge g u.live a z) : Edge g t.live a z := by
  refine rebuild l (endInterval st tu (leftEnd l) (leftEnd r))
    (endInterval st tu (rightEnd l) (rightEnd r)) ?_
  intro i h v
  have hi := Finset.mem_sdiff.mp h
  have old : i ∉ s.b := fun m => clear l v (Finset.mem_sdiff.mpr ⟨m,fun e => hi.2 (st.2 e)⟩)
  have bl := ((bs.2 a z l).2 i v.1 v.2).2 old
  exact ((bu.2 a z r).2 i v.1 v.2).1 bl (tu.1 hi.1)

def Forget (t : St) (old : Vtx → Vtx → Prop) (a z : Vtx) :=
  old a z ∧ HasEnds t.live a ∧ HasEnds t.live z

theorem forgetSafe (st : s.atMost t) (tu : t.atMost u) (prior : Edge g s.live a z)
    (future : Edge g u.live a z) (old : Vtx → Vtx → Prop) :
    Forget t old a z ↔ old a z :=
  ⟨fun h => h.1,fun h => ⟨h,endInterval st tu (leftEnd prior) (leftEnd future),
     endInterval st tu (rightEnd prior) (rightEnd future)⟩⟩
#print axioms edgeInterval
#print axioms forgetSafe
end Scan
end Square11.Geometry

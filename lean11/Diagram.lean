import Barrier
namespace Square11.Geometry
set_option maxHeartbeats 1700000
-- All the fields of the diagram refer only to finite types.
structure Diagram where
  lt : Idx → Idx → Prop
  link : Vtx → Vtx → Prop
  face : Vtx → Vtx → Vtx → Prop
  below : Vtx → Vtx → Idx → Prop

def Edge (g : Diagram) (S : State) (a b : Vtx) : Prop :=
  match a,b with
  | .inr l, .inl j => l=0 ∧ j ∈ S ∧ ∀ i ∈ S, ¬g.lt i j
  | .inl i, .inr r => r=2 ∧ i ∈ S ∧ ∀ j ∈ S, ¬g.lt i j
  | .inl i, .inl j => i ∈ S ∧ j ∈ S ∧ g.lt i j ∧ ∀ k ∈ S, g.lt i k → g.lt k j → False
  | _,_ => False

def Bar (g : Diagram) (b d : State) : Prop :=
  (b \ d).Nonempty ∧
  ∀ u v, Edge g (b \ d) u v → g.link u v ∧
   ∀ k, West g.lt u k → East g.lt k v → (g.below u v k ↔ k ∉ b)

def Border (g : Diagram) (S : State) (w : Fin 4) : Prop :=
  ∀ u v, Edge g S u v → g.face u v (wall w)
def FlipFace (g : Diagram) (S : State) (i : Idx) : Prop :=
  ∀ u v, Edge g S u (site i) → Edge g S (site i) v → g.face u (site i) v
inductive History (g : Diagram) : State → State → Nat → Prop where
| endStep {b d} : Bar g b d → b = Finset.univ → Border g (b \ d) 3 → History g b d 0
| enter {b d i k} : Bar g b d → i ∉ b → i ∉ d → FlipFace g (insert i b \ d) i →
    History g (insert i b) d k → History g b d (k+1)
| exitStep {b d i k} : Bar g b d → i ∈ b → i ∉ d → FlipFace g (b \ d) i →
    History g b (insert i d) k → History g b d (k+1)

def Faces (c : Config) (u v w : Vtx) := ∃ p, Touch c u p ∧ Touch c v p ∧ Touch c w p
def Links (c : Config) (u v : Vtx) := ∃ p, Touch c u p ∧ Touch c v p
def dual (c : Config) : Diagram := ⟨Before c, Links c, Faces c, Below c⟩
variable {c : Config} {S : State} {i : Idx} {u v : Vtx} {t : ℝ}
theorem commonEdge (rim0 : Rim c S t) (a : Edge (dual c) S u v) :
    ∃ x, Touch c u (x,t) ∧ Touch c v (x,t) := by
  cases u with
  | inl i =>
    cases v with
    | inl j => exact rim0.2.2.2 i j a
    | inr r =>
      obtain ⟨hr,h⟩ := a
      subst r
      have z := rim0.2.2.1 i h
      exact ⟨1,z,z.1,rfl⟩
  | inr l =>
    cases v with
    | inl j =>
      obtain ⟨hl,h⟩ := a
      subst l
      have z := rim0.2.1 j h
      exact ⟨0,⟨z.1,rfl⟩,z⟩
    | inr r => exact False.elim a

theorem discreteBar {l : Life c} {b d : State} (cl : Clean c 11)
    (q : Slice l t b d) : Bar (dual c) b d := by
  have r := rim cl (q.front cl)
  refine ⟨r.1,?_⟩
  intro u v a
  obtain ⟨x,h,g⟩ := commonEdge r a
  refine ⟨⟨(x,t),h,g⟩,?_⟩
  intro k hw he
  apply noReturn (p:=(x,t)) cl q h g hw he
  intro m
  cases u with
  | inl i =>
    cases v with
    | inl j => exact a.2.2.2 k m hw he
    | inr j => exact a.2.2 k m hw
  | inr i =>
    cases v with
    | inl j => exact a.2.2 k m he
    | inr j => exact a

theorem borderCode {w : Fin 4} (r : Rim c S t) (side : ∀ x, OnSide w (x,t)) :
    Border (dual c) S w := by
  intro u v h
  obtain ⟨x,a,b⟩ := commonEdge r h
  exact ⟨(x,t),a,b,touchQ a,side x⟩

theorem flipCode (r : Joint c S i) : FlipFace (dual c) S i := by
  obtain ⟨p,a,b,d,e⟩ := r
  intro u v h g
  refine ⟨p,?_,a,?_⟩
  · cases u with
    | inl j => exact e j (Or.inr h)
    | inr j =>
      obtain ⟨j0,s⟩ := h
      subst j
      exact ⟨a.1,b s⟩
  · cases v with
    | inl j => exact e j (Or.inl g)
    | inr j =>
      obtain ⟨j2,s⟩ := g
      subst j
      exact ⟨a.1,d s⟩
theorem history {l : Life c} {b d : State} {k : ℕ} (cl : Clean c 11) (tr : Trace l b d k) :
    History (dual c) b d k := by
  induction tr with
  | done e sl r =>
    obtain ⟨t,q⟩ := sl
    exact History.endStep (discreteBar cl q) e (borderCode r (fun _ => rfl))
  | birth ne no sl j _ ih =>
    obtain ⟨t,q⟩ := sl
    exact History.enter (discreteBar cl q) ne no (flipCode j) ih
  | death m no sl j _ ih =>
    obtain ⟨t,q⟩ := sl
    exact History.exitStep (discreteBar cl q) m no (flipCode j) ih

def Recorded (g : Diagram) := ∃ b, Border g b 1 ∧ ∃ k ≤ 22, History g b ∅ k
theorem record (cl : Clean c 11) : Recorded (dual c) := by
  obtain ⟨l,b,h,k,hk,tr⟩ := finite_sweep cl
  exact ⟨b,borderCode h (fun _ => rfl),k,hk,history cl tr⟩
#print axioms record
end Square11.Geometry

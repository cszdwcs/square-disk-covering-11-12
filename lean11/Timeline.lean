import Guard
namespace Square11.Geometry.Scan
set_option maxHeartbeats 800000
variable {g : Diagram} {s t : St} {b d : State} {n : ℕ} {i j : Idx}
inductive Move (g : Diagram) : St → St → Prop
 | enter {b d i} : i ∉ b → i ∉ d → FlipFace g (insert i b \ d) i →
    Move g ⟨b,d⟩ ⟨insert i b,d⟩
 | leave {b d i} : i ∈ b → i ∉ d → FlipFace g (b \ d) i →
    Move g ⟨b,d⟩ ⟨b,insert i d⟩

theorem Move.forward (e : Move g s t) : s.atMost t := by
  cases e
  · exact ⟨Finset.subset_insert _ _,Finset.Subset.refl _⟩
  · exact ⟨Finset.Subset.refl _,Finset.subset_insert _ _⟩

structure Run (g : Diagram) (n : ℕ) where
 st : ℕ → St
 bar : ∀ t, Bar g (st t).b (st t).d
 step : ∀ t, t<n → Move g (st t) (st (t+1))
 done : (st n).b=Finset.univ
 top : Border g (st n).live 3
 fixed : ∀ t, n ≤ t → st t = st n

def Run.prepend (tr : Run g n) (e : Move g s (tr.st 0)) (f : Bar g s.b s.d) :
    Run g (n+1) where
  st := fun t => Nat.casesOn t s tr.st
  bar := by rintro (_|k); exact f; exact tr.bar k
  step := by
    rintro (_|k) hk
    · exact e
    · exact tr.step k (by omega)
  done := tr.done
  top := tr.top
  fixed := by
    rintro (_|k) hk
    · omega
    · exact tr.fixed k (by omega)

theorem timeline (h : History g b d n) : ∃ tr : Run g n, tr.st 0=⟨b,d⟩ := by
  induction h with
  | @endStep b d bs m e =>
    exact ⟨⟨fun _ => ⟨b,d⟩,fun _ => bs,fun _ a => (Nat.not_lt_zero _ a).elim,m,e,fun _ _ => rfl⟩,rfl⟩
  | @enter b d i k bs m z f _ ih =>
    obtain ⟨tr,w⟩ := ih
    have mv : Move g ⟨b,d⟩ (tr.st 0) := w.symm ▸ Move.enter m z f
    exact ⟨tr.prepend mv bs,rfl⟩
  | @exitStep b d i k bs m z f _ ih =>
    obtain ⟨tr,w⟩ := ih
    have mv : Move g ⟨b,d⟩ (tr.st 0) := w.symm ▸ Move.leave m z f
    exact ⟨tr.prepend mv bs,rfl⟩

structure SweepRun (g : Diagram) (n : ℕ) extends Run g n where
 init : (st 0).d=∅
 bottom : Border g (st 0).live 1
theorem timed (h : Legal g) : ∃ n ≤ 22, Nonempty (SweepRun g n) := by
  obtain ⟨b,hb,n,hn,t⟩ := h.1
  obtain ⟨r,hr⟩ := timeline t
  exact ⟨n,hn,⟨⟨r,by rw [hr],by simpa [St.live,hr] using hb⟩⟩⟩

theorem Run.mono (r : Run g n) {a b : ℕ} (h : a ≤ b) : (r.st a).atMost (r.st b) := by
  induction b, h using Nat.le_induction with
  | base => exact refl _
  | succ j hj ih =>
    by_cases q : j < n
    · exact trans ih (r.step j q).forward
    · rwa [r.fixed _ (show n≤j+1 by omega),←r.fixed _ (show n≤j by omega)]

theorem Run.live (r : Run g n) {a b t : ℕ} (l : a≤t) (h : t≤b)
    (i₀ : i ∈ (r.st a).live) (i₁ : i ∈ (r.st b).live) : i ∈ (r.st t).live :=
  liveInterval (r.mono l) (r.mono h) i₀ i₁
theorem Run.edge (r : Run g n) {a b t : ℕ} {x y} (l : a≤t) (h : t≤b)
    (i₀ : Edge g (r.st a).live x y) (i₁ : Edge g (r.st b).live x y) :
    Edge g (r.st t).live x y :=
  edgeInterval (r.bar a) (r.bar b) (r.mono l) (r.mono h) i₀ i₁
theorem Run.fresh (r : Run g n) {a t : ℕ} (at' : a ≤ t) {x y}
    (old : Edge g (r.st a).live x y) (off : ¬Edge g (r.st t).live x y) :
    ¬Edge g (r.st (t+1)).live x y := fun ne => off (r.edge at' (by omega) old ne)

-- Positions on the unprocessed part of the border, in left-up, top-right, right-down order.
inductive Pos where
 | l (time : ℕ)
 | t (key : Idx)
 | r (time : ℕ)
def Future (q : Run g n) (start : ℕ) (i : Idx) : Pos → Prop
 | .l a => start ≤ a ∧ a ≤ n ∧ OccL g (q.st a) i
 | .r a => start ≤ a ∧ a ≤ n ∧ OccR g (q.st a) i
 | .t u => u=i ∧ i ∈ (q.st n).live
def Prior (g : Diagram) : Pos → Pos → Prop
 | .l a, .l b => a < b
 | .l _, _ => True
 | .t a, .t b => g.lt a b
 | .t _, .r _ => True
 | .r a, .r b => b < a
 | _,_ => False
theorem future_order (q : Run g n) {m : ℕ} {p z : Pos}
    (x : g.lt i j) (u : i ∈ (q.st m).live) (v : j ∈ (q.st m).live)
    (l : Future q m i p) (r : Future q m j z) : Prior g p z := by
  cases p <;> cases z <;> simp only [Prior] <;> try trivial
  all_goals simp only [Future] at l r
  · by_contra! h
    exact left_veto (q.mono r.1) (q.mono h) x u l.2.2.2.1 r.2.2
  · exact (left_veto (q.mono r.1) (q.mono r.2.1) x u l.2 r.2.2).elim
  · rw [l.1,r.1];exact x
  · rename_i t1 t2
    rcases le_total t2 t1 with h|h
    · exact (left_veto (q.mono r.1) (q.mono h) x u l.2.2.2.1 r.2.2).elim
    · exact (right_veto (q.mono l.1) (q.mono h) x v r.2.2.2.1 l.2.2).elim
  · exact (right_veto (q.mono l.1) (q.mono l.2.1) x v r.2 l.2.2).elim
  · by_contra! h
    exact right_veto (q.mono l.1) (q.mono h) x v r.2.2.2.1 l.2.2
#print axioms future_order
#print axioms timed
end Square11.Geometry.Scan

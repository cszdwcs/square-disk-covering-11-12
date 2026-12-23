import Advance
namespace Square11.Geometry.Scan
noncomputable section
open Classical
set_option maxHeartbeats 1800000
variable {g : Diagram} {n : ℕ} {E : Fin n → Event} {f : Frame g}
variable {a b c i j k : Idx}
variable {T : Finset (Fin n)} {π : Idx ≃ Idx} {s : Board}

def Terminal (s : Board) := s.fuel = 0 ∧ 11 ≤ s.cap ∧ ∀ i j, i ≠ j → s.load i j ≠ 1

theorem terminal_iff (d : SurfaceData g n E f) (p : Fits g E T π s) :
    (∀ i j, i ≠ j → s.load i j ≠ 1) ↔ Terminal s := by
  refine ⟨fun no => ?_,fun h => h.2.2⟩
  have empty : T = ∅ := by
    by_contra z
    obtain ⟨a,b,ne,v⟩ := d.loose T p.sub (Finset.nonempty_iff_ne_empty.mpr z)
    have w := p.balance _ _ (π.symm.injective.ne ne)
    simp only [Equiv.apply_symm_apply,v] at w
    exact no _ _ (π.symm.injective.ne ne) (by omega)
  refine ⟨by rw [←p.size,empty];rfl,?_,no⟩
  by_contra! lt
  obtain ⟨t,m,_⟩ := p.fresh ⟨s.cap,lt⟩ le_rfl
  simp [empty] at m

inductive Search (accept : Board → Prop) : Board → Prop where
  | stop {s} (closed : ∀ i j, i ≠ j → s.load i j ≠ 1)
      (done : Terminal s → accept s) : Search accept s
  | split {s i j} (ne : i ≠ j) (one : s.load i j = 1)
      (kids : 0 < s.fuel → ∀ k, Allowed s i j k → Search accept (s.push i j k)) :
      Search accept s

theorem searchSound {accept : Board → Prop} (h : Legal g) (d : SurfaceData g n E f)
    (p : Fits g E T π s) (tree : Search accept s) :
    ∃ b σ, Terminal b ∧ accept b ∧ (∀ a : Idx, a.val < s.cap → σ a = π a) ∧
      Fits g E ∅ σ b := by
  induction tree generalizing T π with
  | stop closed done =>
    have z := (terminal_iff d p).mp closed
    have e : T=∅ := Finset.card_eq_zero.mp (p.size.trans z.1)
    subst T
    exact ⟨_,_,z,done z,fun _ _ => rfl,p⟩
  | @split s i j ne one kids ih =>
    obtain ⟨k,w,t,m,σ,fix,q⟩ := completeStep h d p ne one
    have pos : 0 < s.fuel := p.size ▸ Finset.card_pos.mpr ⟨t,m⟩
    obtain ⟨b,τ,z,a,u,v⟩ := ih pos k w q
    exact ⟨b,τ,z,a,fun x hx =>
      (u x (lt_of_lt_of_le hx (le_max_left _ _))).trans (fix x hx),v⟩

theorem canSearch (s : Board) : Search Terminal s := by
  suffices ∀ m, ∀ b : Board, b.fuel ≤ m → Search Terminal b from this _ s le_rfl
  intro m
  induction m with
  | zero =>
    intro b v
    by_cases no : ∀ i j, i ≠ j → b.load i j ≠ 1
    · exact .stop no id
    push_neg at no
    obtain ⟨i,j,ne,e⟩ := no
    exact .split ne e (fun pos => by omega)
  | succ m ih =>
    intro b v
    by_cases no : ∀ i j, i ≠ j → b.load i j ≠ 1
    · exact .stop no id
    push_neg at no
    obtain ⟨i,j,ne,e⟩ := no
    exact .split ne e (fun _ k _ => ih _ (by simp only [Board.push];omega))
#print axioms searchSound
#print axioms canSearch
end
end Square11.Geometry.Scan

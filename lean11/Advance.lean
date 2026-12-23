import Peel
namespace Square11.Geometry.Scan
noncomputable section
open Classical
set_option maxHeartbeats 1800000
variable {g : Diagram} {n : ℕ} {E : Fin n → Event} {f : Frame g}
variable {a b c i j k : Idx}
variable {T : Finset (Fin n)} {π : Idx ≃ Idx} {s : Board}

def Board.push (s : Board) (i j k : Idx) : Board where
  cap := max s.cap (k.val+1)
  fuel := s.fuel - 1
  load a b := s.load a b + count (inTri i j k a ∧ inTri i j k b)
  seen a b c := s.seen a b c ∨ (a=i ∧ b=j ∧ c=k)

def Allowed (s : Board) (i j k : Idx) :=
  i ≠ k ∧ j ≠ k ∧ k.val ≤ s.cap ∧ s.load i k < 2 ∧ s.load j k < 2

theorem Fits.pick (p : Fits g E T π s) (ne : i ≠ j) (one : s.load i j = 1) :
    ∃ t ∈ T, Includes (E t) (π i) (π j) := by
  have z := p.balance i j ne
  dsimp at z
  exact takeEdge (by omega)

theorem Fits.advance (p : Fits g E T π s) (one : s.load i j = 1)
    {t} (mt : t ∈ T) (u : i ≠ k) (v : j ≠ k) (small : k.val ≤ s.cap)
    (fa : g.face (site (π i)) (site (π j)) (site (π k)))
    (ap : ∀ a, Appears (E t) (π a) ↔ inTri i j k a) :
    Allowed s i j k ∧ Fits g E (T.erase t) π (s.push i j k) := by
  have e (a b : Idx) (ne : a ≠ b) :
      let z := (s.push i j k).load a b + useCount E (T.erase t) (π a) (π b)
      z=0 ∨ z=2 := by
    have w := eraseCount mt E (π a) (π b)
    simp only [Includes,ap] at w
    have z := p.balance _ _ ne
    dsimp [Board.push] at z ⊢
    omega
  have lim (a : Idx) (ne : a ≠ k) (m : inTri i j k a) : s.load a k < 2 := by
    have z := e _ _ ne
    have y : inTri i j k k := Or.inr (Or.inr rfl)
    simp [Board.push,count,m,y] at z
    omega
  obtain ⟨x,y⟩ := p.free i j (by omega)
  have low (a : Idx) (m : inTri i j k a) : a.val < (s.push i j k).cap := by
    dsimp [Board.push];rcases m with rfl|rfl|rfl <;> omega
  refine ⟨⟨u,v,small,lim i u (Or.inl rfl),lim j v (Or.inr (Or.inl rfl))⟩,
    (Finset.erase_subset _ _).trans p.sub,?_,?_,e,?_,?_⟩
  · rw [Finset.card_erase_of_mem mt,p.size];rfl
  · intro a h
    obtain ⟨r,mr,ha⟩ := p.fresh a (le_trans (le_max_left _ _) h)
    refine ⟨r,Finset.mem_erase.mpr ⟨?_,mr⟩,ha⟩
    rintro rfl
    exact (not_lt.mpr h) (low a ((ap a).mp ha))
  · intro a b h
    by_cases m : inTri i j k a ∧ inTri i j k b
    · exact ⟨low a m.1,low b m.2⟩
    simp [Board.push,count,m] at h
    obtain ⟨l,r⟩ := p.free _ _ h
    dsimp [Board.push];omega
  · intro a b c h
    rcases h with h|⟨rfl,rfl,rfl⟩
    · obtain ⟨z,l,r,w⟩ := p.faces _ _ _ h
      exact ⟨z,lt_of_lt_of_le l (le_max_left _ _),lt_of_lt_of_le r (le_max_left _ _),
        lt_of_lt_of_le w (le_max_left _ _)⟩
    · exact ⟨fa,lt_of_lt_of_le x (le_max_left _ _),lt_of_lt_of_le y (le_max_left _ _),
        lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)⟩

theorem chooseName (s : Board) (c : Idx) : ∃ (ρ : Idx ≃ Idx) (k : Idx),
    (∀ a : Idx, a.val < s.cap → ρ a = a) ∧ ρ k = c ∧ k.val ≤ s.cap := by
  by_cases h : c.val ≤ s.cap
  · exact ⟨Equiv.refl _,c,fun _ _ => rfl,rfl,h⟩
  let k : Idx := ⟨s.cap,by omega⟩
  refine ⟨Equiv.swap k c,k,?_,Equiv.swap_apply_left _ _,le_rfl⟩
  intro a ha
  have : k.val = s.cap := rfl
  have ak : a ≠ k := fun e => (ne_of_lt ha) (congrArg Fin.val e)
  have ac : a ≠ c := fun e => (ne_of_lt (lt_trans ha (lt_of_not_ge h))) (congrArg Fin.val e)
  exact Equiv.swap_apply_of_ne_of_ne ak ac

theorem completeStep (h : Legal g) (d : SurfaceData g n E f) (p : Fits g E T π s)
    (ne : i ≠ j) (one : s.load i j = 1) :
    ∃ k, Allowed s i j k ∧ ∃ t ∈ T, ∃ σ : Idx ≃ Idx,
      (∀ a : Idx, a.val < s.cap → σ a = π a) ∧ Fits g E (T.erase t) σ (s.push i j k) := by
  obtain ⟨t,mt,inc⟩ := p.pick ne one
  obtain ⟨c,u,v,fa,ap⟩ := thirdVertex h d (p.sub mt) (π.injective.ne ne) inc
  obtain ⟨ρ,k,fix,r,small⟩ := chooseName s (π.symm c)
  let σ := ρ.trans π
  have eq (a : Idx) (ha : a.val < s.cap) : σ a = π a := congrArg π (fix a ha)
  obtain ⟨x,y⟩ := p.free i j (by omega)
  have z : σ k = c := by simp [σ,r]
  rw [←eq i x,←z] at u
  rw [←eq j y,←z] at v
  rw [←eq i x,←eq j y,←z] at fa ap
  have m : ∀ a, Appears (E t) (σ a) ↔ inTri i j k a := by
    intro a;rw [ap];simp [inTri]
  have w : Fits g E T σ s := p.change ρ fix
  obtain ⟨l,b⟩ := w.advance one mt (fun e => u (congrArg σ e)) (fun e => v (congrArg σ e)) small fa m
  exact ⟨k,l,t,mt,σ,eq,b⟩
#print axioms completeStep
end
end Square11.Geometry.Scan

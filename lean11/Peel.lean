import FaceBudget
namespace Square11.Geometry.Scan
noncomputable section
open Classical
set_option maxHeartbeats 1500000
variable {g : Diagram} {n : ℕ} {E : Fin n → Event} {f : Frame g}
variable {a b c i j k : Idx}

def inTri (a b c i : Idx) := i=a ∨ i=b ∨ i=c

theorem thirdVertex (h : Legal g) (d : SurfaceData g n E f)
    {t} (m : t ∈ Internal E) (ne : i ≠ j) (p : Includes (E t) i j) :
    ∃ k, i ≠ k ∧ j ≠ k ∧ g.face (site i) (site j) (site k) ∧
      ∀ a, Appears (E t) a ↔ inTri i j k a := by
  obtain ⟨fa,o⟩ := d.triangles t m
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := (Finset.mem_filter.mp m).2
  unfold Between at o
  rw [hx,hy] at fa o
  have l : g.lt x (E t).i := o.1
  have r : g.lt (E t).i y := o.2
  have u := (order h).ne l
  have v := (order h).ne r
  have w := (order h).ne ((order h).trans _ _ _ l r)
  simp only [Includes,Appears,hx,hy,site,Sum.inl.injEq] at p
  have aux : ∃ k, i ≠ k ∧ j ≠ k ∧ g.face (site i) (site j) (site k) ∧
       ∀ a, (x=a ∨ (E t).i=a ∨ y=a) ↔ inTri i j k a := by
    rcases p with ⟨p|p|p,q|q|q⟩ <;> subst i <;> subst j
    · contradiction
    · exact ⟨y,w,v,fa,by unfold inTri;grind⟩
    · exact ⟨_,u,v.symm,swap h (turn h (turn h fa)),by unfold inTri;grind⟩
    · exact ⟨y,v,w,swap h fa,by unfold inTri;grind⟩
    · contradiction
    · exact ⟨x,u.symm,w.symm,turn h fa,by unfold inTri;grind⟩
    · exact ⟨_,v.symm,u,turn h (turn h fa),by unfold inTri;grind⟩
    · exact ⟨x,w.symm,u.symm,swap h (turn h fa),by unfold inTri;grind⟩
    · contradiction
  simpa only [Appears,hx,hy,site,Sum.inl.injEq] using aux

theorem eraseCount {T : Finset (Fin n)} {t} (mt : t ∈ T) (E : Fin n → Event) (a b : Idx) :
    useCount E (T.erase t) a b + count (Includes (E t) a b) = useCount E T a b :=
  Finset.sum_erase_add _ _ mt

theorem takeEdge {T : Finset (Fin n)} (one : useCount E T a b = 1) :
    ∃ t ∈ T, Includes (E t) a b := by
  by_contra! no
  have z : useCount E T a b = 0 :=
    Finset.sum_eq_zero (fun t mt => if_neg (no t mt))
  omega

structure Board where
  cap : ℕ
  fuel : ℕ
  load : Idx → Idx → ℕ
  seen : Idx → Idx → Idx → Prop

structure Fits (g : Diagram) (E : Fin n → Event) (T : Finset (Fin n))
    (π : Idx ≃ Idx) (s : Board) : Prop where
  sub : T ⊆ Internal E
  size : T.card = s.fuel
  fresh : ∀ i : Idx, s.cap ≤ i.val → ∃ t ∈ T, Appears (E t) (π i)
  balance : ∀ i j, i ≠ j → let v := s.load i j + useCount E T (π i) (π j)
                          v=0 ∨ v=2
  free : ∀ i j, s.load i j ≠ 0 → i.val < s.cap ∧ j.val < s.cap
  faces : ∀ i j k, s.seen i j k → g.face (site (π i)) (site (π j)) (site (π k)) ∧
      i.val < s.cap ∧ j.val < s.cap ∧ k.val < s.cap

variable {T : Finset (Fin n)} {π : Idx ≃ Idx} {s : Board}

theorem Fits.change (p : Fits g E T π s) (ρ : Idx ≃ Idx)
    (fix : ∀ a : Idx, a.val < s.cap → ρ a = a) : Fits g E T (ρ.trans π) s := by
  have stable (a : Idx) : (ρ a).val < s.cap ↔ a.val < s.cap := by
    constructor
    · intro h
      rwa [ρ.injective (fix _ h)] at h
    · intro h; rwa [fix _ h]
  refine ⟨p.sub,p.size,fun i hi => p.fresh _ (le_of_not_gt fun e =>
    (not_lt.mpr hi) ((stable i).mp e)),?_,p.free,?_⟩
  · intro i j ne
    have eq : s.load i j = s.load (ρ i) (ρ j) := by
      by_cases h : i.val < s.cap ∧ j.val < s.cap
      · rw [fix _ h.1,fix _ h.2]
      · have a : s.load i j = 0 := by by_contra w;exact h (p.free _ _ w)
        have b : s.load (ρ i) (ρ j) = 0 := by
          by_contra w
          exact h (by simpa only [stable] using p.free _ _ w)
        rw [a,b]
    rw [eq];exact p.balance _ _ (ρ.injective.ne ne)
  · intro i j k h
    obtain ⟨u,a,b,c⟩ := p.faces i j k h
    simp only [Equiv.trans_apply,fix _ a,fix _ b,fix _ c]
    exact ⟨u,a,b,c⟩
#print axioms thirdVertex
#print axioms Fits.change
end
end Square11.Geometry.Scan

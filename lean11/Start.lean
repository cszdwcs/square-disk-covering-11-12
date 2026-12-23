import Normalize
namespace Square11.Geometry.Scan
noncomputable section
open Classical
set_option maxHeartbeats 1800000
variable {g : Diagram} {n : ℕ} {E : Fin n → Event} {f : Frame g}
variable {a b c i j k : Idx}
variable {T : Finset (Fin n)} {π : Idx ≃ Idx} {s : Board}

theorem noAcross (h : Legal g) (f : Frame g) (m : across (frameRow f) i j) :
    ¬ g.link (site i) (site j) := by
  intro e
  have l := @chainTouch _ _ _ _ _ h f.l (sym h (links h f.cd).1)
  have b := @chainTouch _ _ _ _ _ h f.d (links h f.cb).2.2
  have r := @chainTouch _ _ _ _ _ h f.r (links h f.cc).1
  have t := @chainTouch _ _ _ _ _ h f.t (links h f.cc).2.2
  rcases m with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · exact sepH h _ _ (Or.inr e) (l x) (r y)
  · exact sepH h _ _ (Or.inr (sym h e)) (l x) (r y)
  · exact sepV h _ _ (Or.inr e) (b x) (t y)
  · exact sepV h _ _ (Or.inr (sym h e)) (b x) (t y)

theorem absentZero {cap : ℕ} {r : Rows} (h : i=a ∨ i=b) (m : ¬present r i) :
    (startBoard r cap).load a b = 0 := by
  unfold present at m
  push_neg at m
  have n : ¬across r a b := by unfold across;grind
  simp only [startBoard,n,if_false,perimeter,noLabel h m.1,noLabel h m.2.1,
    noLabel h m.2.2.1,noLabel h m.2.2.2,add_zero]

theorem startFits (h : Legal g) (z : SurfaceData g n E f)
    {r : Rows} {d : Fin 8} {m : ℕ} (eq : frameRow f = rename π (oriented d r))
    (lim : ∀ i : Idx, present r i → i.val < m) :
    Fits g E (Internal E) π (startBoard r m) := by
  refine ⟨Finset.Subset.refl _,?_,?_,?_,?_,by simp [startBoard]⟩
  · have w := (normalized eq 0 0).2.2.2
    have v := z.size
    dsimp [startBoard];omega
  · intro i hi
    exact (z.allSites _).resolve_left fun e =>
      (not_lt.mpr hi) (lim i ((normalized eq i i).1.mp e))
  · intro i j ne
    dsimp only [startBoard]
    obtain ⟨_,b,u,_⟩ := normalized eq i j
    split
    · next q =>
      have no := noAcross h f (b.mpr q)
      have v : useCount E (Internal E) (π i) (π j) = 0 := by
        apply Finset.sum_eq_zero
        intro t mt
        apply if_neg
        intro inc
        obtain ⟨_,_,_,fa,_⟩ := thirdVertex h z mt (π.injective.ne ne) inc
        exact no (links h fa).1
      simp [v]
    · rw [←u]; exact z.degree _ _ (π.injective.ne ne)
  · intro i j ne
    exact ⟨lim i (by by_contra w;exact ne (absentZero (cap:=m) (Or.inl rfl) w)),
           lim j (by by_contra w;exact ne (absentZero (cap:=m) (Or.inr rfl) w))⟩

#print axioms startFits
end
end Square11.Geometry.Scan

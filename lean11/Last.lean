import Original
namespace Square11.Geometry

-- Purely combinatorial: no radius, center or assignment is part of this subtype.
def Missing (t : Book) := { g : Diagram // Legal g ∧
  ∀ (σ : Idx ≃ Idx) (w : Wall → Wall), Sym w →
   ¬ (Motif (Relabel g.face σ w) ∨ MatchBook (Relabel g.face σ w) t) }

instance (t : Book) : Finite (Missing t) := by
  unfold Missing
  infer_instance

theorem catalogue_criterion (t : Book) : IsEmpty (Missing t) ↔ Exhausts t := by
  classical
  constructor
  · intro emp g legalG
    by_contra! h
    exact emp.false ⟨g,legalG,fun σ w s => not_or.mpr (h σ w s)⟩
  · intro full
    constructor
    rintro ⟨g,legalG,miss⟩
    obtain ⟨σ,w,s,m⟩ := full g legalG
    exact miss σ w s m

-- An unconditionally verified implication from any counterexample to a finite obstruction.
theorem counterexample_to_discrete (c : Config) (r : ℝ) (cv : Cover c r)
    (small : r ≤ lower) :
    ∃ z : Missing catalogue, Embeds z.val (clip c) r := by
  have hτ : r < 21251650/100000000 := by
    unfold lower at small
    linarith
  obtain ⟨⟨g,hg⟩,e⟩ := original_radius c r cv (by linarith)
  have bad : ∀ (σ : Idx ≃ Idx) (w : Wall → Wall), Sym w →
      ¬ (Motif (Relabel g.face σ w) ∨ MatchBook (Relabel g.face σ w) catalogue) := by
    intro σ w h z
    obtain ⟨f,hf⟩ := h.apply
    have A := transform (show Has g.face (clip c) r from e) σ hf
    rcases z with m|q
    · exact not_lt_of_ge small (survivorLower _ _ cv.1 (motif_contact A m))
    · exact not_lt_of_ge hτ.le (all_rows_excluded _ cv.1
        (catalogue.forget _ _ (linked A catalogue q)))
  exact ⟨⟨g,hg,bad⟩,e⟩

theorem strict_interval_if_empty (h : IsEmpty (Missing catalogue)) :
    (∀ (c : Config) (r : ℝ), Cover c r → lower < r) ∧
    Cover centers rad ∧ rad-lower = (1:ℝ)/10^38 := by
  refine ⟨?_,upper,bracket_width⟩
  intro c r cov
  by_contra! le
  obtain ⟨g,_⟩ := counterexample_to_discrete c r cov le
  exact h.false g

theorem boundary_of_empty (h : IsEmpty (Missing catalogue)) : BoundaryReduction catalogue :=
  reduction ((catalogue_criterion catalogue).mp h)

#print axioms original_radius
#print axioms catalogue_criterion
#print axioms counterexample_to_discrete
#print axioms strict_interval_if_empty
#print axioms boundary_of_empty
end Square11.Geometry

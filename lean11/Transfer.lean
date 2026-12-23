import Decode
import Motif
import Combined
namespace Square11.Geometry

def Exhausts (t : Book) : Prop :=
  ∀ g : Diagram, Legal g →
    ∃ (σ : Idx ≃ Idx) (w : Wall → Wall), Sym w ∧
      (Motif (Relabel g.face σ w) ∨ MatchBook (Relabel g.face σ w) t)

theorem reduction {t : Book} (complete : Exhausts t) : BoundaryReduction t := by
  intro c r hc s h hs
  obtain ⟨b,g,legalG,embedG,coverB,nearB⟩ :=
    continuous_to_finite c r s hc h (by linarith)
  obtain ⟨σ,w,hw,which⟩ := complete g legalG
  obtain ⟨f,hf⟩ := hw.apply
  have E := transform (show Has g.face b s from embedG) σ hf
  refine ⟨act b σ f,transformCover coverB σ hf,⟨σ.symm,f,hf.dist,hf.ok,?_⟩,?_⟩
  · intro i p q
    simp only [act,Equiv.apply_symm_apply,hf.dist]
    exact nearB i p q
  · exact Or.imp (motif_contact E) (linked E t) which

theorem interval_if_exhaustive (complete : Exhausts catalogue) :
    (∀ (c : Config) (r : ℝ), Cover c r → lower ≤ r) ∧
    Cover centers rad ∧ rad-lower = (1:ℝ)/10^38 :=
  sharp_bracket_if_reduced (reduction complete)

theorem optimal_if_exhaustive_and_attained (complete : Exhausts catalogue)
    (ρ : ℝ) (hlt : ρ < 21251650/100000000)
    (z : Stress) (hz : z.Valid ρ) (u : Config) (hu : Cover u ρ) : Optimal u ρ :=
  optimal_if_certified (reduction complete) ρ hlt z hz u hu

#print axioms continuous_to_finite
#print axioms reduction
#print axioms interval_if_exhaustive
#print axioms optimal_if_exhaustive_and_attained
end Square11.Geometry

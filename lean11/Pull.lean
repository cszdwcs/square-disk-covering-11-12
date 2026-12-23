import Border
namespace Square11.Geometry.Scan
noncomputable section
open Classical
set_option maxHeartbeats 1800000
variable {g : Diagram} {n : ℕ} {E : Fin n → Event} {f : Frame g}
variable {a b c i j k : Idx}
variable {T : Finset (Fin n)} {π : Idx ≃ Idx} {s : Board}
theorem borderPull {r : Rows} {d : Fin 8} (h : Legal g)
    (eq : frameRow f = rename π (oriented d r)) :
    ∃ w, Sym w ∧ Border (Relabel g.face π w) r := by
  have b := borderFrame h f
  rw [eq] at b
  obtain ⟨l,b,r',t⟩ := b
  fin_cases d <;> simp only [rename,oriented,List.map_reverse] at l b r' t
  · let τ : Wall → Wall := id
    exact ⟨τ,Sym.unit,
      Strip.pull (τ:=τ) (π:=π) l,
      Strip.pull (τ:=τ) (π:=π) b,
      Strip.pull (τ:=τ) (π:=π) r',
      Strip.pull (τ:=τ) (π:=π) t⟩
  · let τ : Wall → Wall := (id ∘ tr)
    exact ⟨τ,(Sym.unit.trans),
      Strip.pull (τ:=τ) (π:=π) b,
      Strip.pull (τ:=τ) (π:=π) l,
      Strip.pull (τ:=τ) (π:=π) t,
      Strip.pull (τ:=τ) (π:=π) r'⟩
  · let τ : Wall → Wall := (((id ∘ tr) ∘ mx) ∘ tr)
    exact ⟨τ,(((Sym.unit.trans).refl).trans),
      Strip.pull (τ:=τ) (π:=π) l.back,
      Strip.pull (τ:=τ) (π:=π) t,
      Strip.pull (τ:=τ) (π:=π) r'.back,
      Strip.pull (τ:=τ) (π:=π) b⟩
  · let τ : Wall → Wall := ((((id ∘ tr) ∘ tr) ∘ mx) ∘ tr)
    exact ⟨τ,((((Sym.unit.trans).trans).refl).trans),
      Strip.pull (τ:=τ) (π:=π) b.back,
      Strip.pull (τ:=τ) (π:=π) r',
      Strip.pull (τ:=τ) (π:=π) t.back,
      Strip.pull (τ:=τ) (π:=π) l⟩
  · let τ : Wall → Wall := (id ∘ mx)
    exact ⟨τ,(Sym.unit.refl),
      Strip.pull (τ:=τ) (π:=π) r',
      Strip.pull (τ:=τ) (π:=π) b.back,
      Strip.pull (τ:=τ) (π:=π) l,
      Strip.pull (τ:=τ) (π:=π) t.back⟩
  · let τ : Wall → Wall := ((id ∘ tr) ∘ mx)
    exact ⟨τ,((Sym.unit.trans).refl),
      Strip.pull (τ:=τ) (π:=π) t,
      Strip.pull (τ:=τ) (π:=π) l.back,
      Strip.pull (τ:=τ) (π:=π) b,
      Strip.pull (τ:=τ) (π:=π) r'.back⟩
  · let τ : Wall → Wall := ((((id ∘ mx) ∘ tr) ∘ mx) ∘ tr)
    exact ⟨τ,((((Sym.unit.refl).trans).refl).trans),
      Strip.pull (τ:=τ) (π:=π) r'.back,
      Strip.pull (τ:=τ) (π:=π) t.back,
      Strip.pull (τ:=τ) (π:=π) l.back,
      Strip.pull (τ:=τ) (π:=π) b.back⟩
  · let τ : Wall → Wall := (((((id ∘ tr) ∘ mx) ∘ tr) ∘ mx) ∘ tr)
    exact ⟨τ,(((((Sym.unit.trans).refl).trans).refl).trans),
      Strip.pull (τ:=τ) (π:=π) t.back,
      Strip.pull (τ:=τ) (π:=π) r'.back,
      Strip.pull (τ:=τ) (π:=π) b.back,
      Strip.pull (τ:=τ) (π:=π) l.back⟩
#print axioms borderPull
end
end Square11.Geometry.Scan

import Pull
import Index11
namespace Square11.Geometry.Scan
noncomputable section
open Classical
set_option maxHeartbeats 1800000
variable {g : Diagram} {n : ℕ} {E : Fin n → Event} {f : Frame g}
variable {a b c i j k : Idx}
variable {T : Finset (Fin n)} {π : Idx ≃ Idx} {s : Board}

def Certified (r : Rows) (s : Board) :=
  ∀ G : FaceTable, (∀ a b c, G a b c → G b a c ∧ G b c a) →
    Border G r → (∀ i j k, s.seen i j k → G (site i) (site j) (site k)) →
    ∃ σ : Idx ≃ Idx, Motif (Relabel G σ id) ∨ Table.found (Relabel G σ id) index11

def Forest : Prop := ∀ r ∈ patterns, ∃ m : ℕ, (∀ i : Idx, present r i → i.val < m) ∧
  Search (Certified r) (startBoard r m)

theorem forest_keys (forest : Forest) : KeyExhaustive := by
  intro g h
  obtain ⟨f,⟨r,mem,d,π,eq⟩,n,_,E,z⟩ := reduceSurface h
  obtain ⟨m,lim,tree⟩ := forest r mem
  obtain ⟨s,σ,_,accept,fix,q⟩ := searchSound h z (startFits h z eq lim) tree
  have eq' : frameRow f = rename σ (oriented d r) := by
    have same (l : List Idx) (sub : ∀ i ∈ l, present r i) : l.map π = l.map σ :=
      List.map_congr_left fun i hi => (fix i (lim _ (sub i hi))).symm
    have l := same r.1 (fun _ hi => Or.inl hi)
    have b := same r.2.1 (fun _ hi => Or.inr (Or.inl hi))
    have u := same r.2.2.1 (fun _ hi => Or.inr (Or.inr (Or.inl hi)))
    have t := same r.2.2.2 (fun _ hi => Or.inr (Or.inr (Or.inr hi)))
    rw [eq]
    fin_cases d <;> simp only [rename,oriented,List.map_reverse,l,b,u,t]
  obtain ⟨w,sw,bor⟩ := borderPull h eq'
  obtain ⟨ρ,c⟩ := accept (Relabel g.face σ w) (fun _ _ _ fa => facesym h fa) bor
    (fun i j k e => (q.faces i j k e).1)
  have re : Relabel (Relabel g.face σ w) ρ id = Relabel g.face (ρ.trans σ) w := by
    funext a b c
    have y (v : Vtx) : Sum.map σ w (Sum.map ρ (id : Wall → Wall) v) =
        Sum.map (ρ.trans σ) w v := by cases v <;> rfl
    simp only [Relabel,y]
  rw [re] at c
  exact ⟨_,_,sw,c⟩

theorem empty_of_forest (forest : Forest) : IsEmpty (Missing catalogue) :=
  empty_of_keys (forest_keys forest)
#print axioms empty_of_forest
end
end Square11.Geometry.Scan

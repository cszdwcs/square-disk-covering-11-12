import Legal
namespace Square11.Geometry
set_option maxHeartbeats 2500000
abbrev Wall := Fin 4
def mx (i : Wall) : Wall := match i.val with
| 0 => 2
| 2 => 0
| _ => i
def tr (i : Wall) : Wall := match i.val with
| 0 => 1
| 1 => 0
| 2 => 3
| _ => 2
inductive Sym : (Wall → Wall) → Prop
| unit : Sym id
| refl {w} : Sym w → Sym (w ∘ mx)
| trans {w} : Sym w → Sym (w ∘ tr)

structure Acts (w : Wall → Wall) (f : Pt → Pt) : Prop where
  dist : ∀ p q, D (f p) (f q) = D p q
  ok : ∀ p, Q p ↔ Q (f p)
  sur : Function.Surjective f
  side : ∀ p i, OnSide (w i) p → OnSide i (f p)
theorem compose {w v : Wall → Wall} {f g : Pt → Pt} (hf : Acts w f) (hg : Acts v g) :
    Acts (w ∘ v) (g ∘ f) :=
  ⟨fun p q => (hg.dist _ _).trans (hf.dist p q),fun p => (hf.ok p).trans (hg.ok _),
    hg.sur.comp hf.sur,fun p i e => hg.side _ i (hf.side _ (v i) e)⟩
theorem mxActs : Acts mx flipX := by
  constructor
  · intro p q; simp only [flipX,D];ring
  · intro p; simp only [Q,flipX];constructor <;> rintro ⟨a,b,c,d⟩ <;>
      exact ⟨by linarith,by linarith,c,d⟩
  · intro p; exact ⟨flipX p,by simp [flipX]⟩
  · intro p i; fin_cases i <;> simp [mx,OnSide,flipX] <;> intro h <;> linarith
theorem trActs : Acts tr Prod.swap := by
  constructor
  · intro p q; simp [D,add_comm]
  · intro p; simp only [Q,Prod.fst_swap,Prod.snd_swap];constructor <;>
      rintro ⟨a,b,c,d⟩ <;> exact ⟨c,d,a,b⟩
  · intro p; exact ⟨p.swap,rfl⟩
  · intro p i;fin_cases i <;> simp [tr,OnSide]
theorem Sym.apply {w} (s : Sym w) : ∃ f, Acts w f := by
  induction s with
  | unit => exact ⟨id,fun _ _ => rfl,fun _ => Iff.rfl,Function.surjective_id,fun _ _ e => e⟩
  | refl _ ih =>
    obtain ⟨f,g⟩ := ih
    exact ⟨_,compose g mxActs⟩
  | trans _ ih =>
    obtain ⟨f,g⟩ := ih
    exact ⟨_,compose g trActs⟩

abbrev FaceTable := Vtx → Vtx → Vtx → Prop
def Relabel (G : FaceTable) (σ : Idx ≃ Idx) (w : Wall → Wall) : FaceTable :=
  fun a b c => G (Sum.map σ w a) (Sum.map σ w b) (Sum.map σ w c)
def Has (G : FaceTable) (c : Config) (s : ℝ) :=
  ∀ u v w, G u v w → ∃ p, Q p ∧ Satisfies c s p u ∧ Satisfies c s p v ∧ Satisfies c s p w
def act (c : Config) (σ : Idx ≃ Idx) (f : Pt → Pt) : Config := fun i => f (c (σ i))

theorem transform {G : FaceTable} {c : Config} {s : ℝ} (h : Has G c s)
    (σ : Idx ≃ Idx) {w f} (af : Acts w f) : Has (Relabel G σ w) (act c σ f) s := by
  have e (i : Vtx) (p : Pt) (m : Satisfies c s p (Sum.map σ w i)) :
      Satisfies (act c σ f) s (f p) i := by
    cases i with
    | inl j =>
      change D (f p) (f (c (σ j))) ≤ s^2
      rw [af.dist];exact m
    | inr j => exact af.side p j m
  intro i j k g
  obtain ⟨p,q,a,b,d⟩ := h _ _ _ g
  exact ⟨f p,(af.ok p).mp q,e _ p a,e _ p b,e _ p d⟩
theorem transformCover {c : Config} {s : ℝ} (h : Cover c s) (σ : Idx ≃ Idx)
    {w f} (af : Acts w f) : Cover (act c σ f) s := by
  refine ⟨h.1,?_⟩
  intro p hp
  obtain ⟨q,rfl⟩ := af.sur p
  obtain ⟨i,m⟩ := h.2 q ((af.ok _).mpr hp)
  refine ⟨σ.symm i,?_⟩
  simp only [act,Equiv.apply_symm_apply,af.dist]
  exact m
#print axioms transform
end Square11.Geometry

import Book
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
namespace Square11
namespace Geometry
abbrev Idx := Fin 11
abbrev Config := Idx → Pt

theorem avoid {S : Set ℝ} (hs : S.Finite) {a b : ℝ} (hab : a < b) :
    ∃ x, a < x ∧ x < b ∧ x ∉ S := by
  classical
  have hn : ∀ s : Finset ℝ, ∀ u : ℝ, u < b → ∃ x, u < x ∧ x < b ∧ x ∉ s := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro u hu
      obtain ⟨x,h,g⟩ := exists_between hu
      exact ⟨x,h,g,by simp⟩
    | @insert y s hy ih =>
      intro u hu
      obtain ⟨x,h,g,p⟩ := ih u hu
      by_cases e : x = y
      · obtain ⟨z,hz,gz,pz⟩ := ih x g
        exact ⟨z,lt_trans h hz,gz,by simp [pz,←e,ne_of_gt hz]⟩
      · exact ⟨x,h,g,by simp [e,p]⟩
  obtain ⟨x,h,g,p⟩ := hn hs.toFinset a hab
  exact ⟨x,h,g,by simpa using p⟩

theorem near {S : Set ℝ} (hs : S.Finite) {a e : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1)
    (he : 0 < e) : ∃ x, 0 < x ∧ x < 1 ∧ |x-a| < e ∧ x ∉ S := by
  obtain ⟨x,h,g,p⟩ := avoid hs (a:=max 0 (a-e)) (b:=min 1 (a+e))
    (by rw [max_lt_iff]; constructor <;> rw [lt_min_iff] <;> constructor <;> linarith)
  rw [max_lt_iff] at h
  rw [lt_min_iff] at g
  exact ⟨x,h.1,g.1,abs_lt.mpr ⟨by linarith,by linarith⟩,p⟩

theorem circle_finite (x : ℝ) (p : Pt) (r : ℝ) : {y : ℝ | D p (x,y) = r}.Finite := by
  classical
  by_cases h : ∃ y, D p (x,y) = r
  · obtain ⟨y,hy⟩ := h
    apply ((Set.finite_singleton y).union (Set.finite_singleton (2*p.2-y))).subset
    intro t ht
    change D p (x,t) = r at ht
    simp only [D] at ht hy
    have e : (t-y)*(t-(2*p.2-y)) = 0 := by nlinarith
    exact Or.imp sub_eq_zero.mp sub_eq_zero.mp (mul_eq_zero.mp e)
  · exact Set.finite_empty.subset (fun y hy => (h ⟨y,hy⟩).elim)

theorem line_diff {a b p q : Pt} (hp : D p a = D p b) (hq : D q a = D q b) :
    (a.1-b.1)*(p.1-q.1)+(a.2-b.2)*(p.2-q.2)=0 := by
  unfold D at *
  linarith

theorem edge_unique {a b : Pt} (hx : a.1 ≠ b.1) (hy : a.2 ≠ b.2) (t : ℝ) :
    {p : Pt | D p a = D p b ∧ (p.1=t ∨ p.2=t)}.Finite := by
  have v : {p : Pt | D p a = D p b ∧ p.1=t}.Subsingleton := by
    rintro p ⟨hp,ep⟩ q ⟨hq,eq⟩
    have g := line_diff hp hq
    rw [ep,eq,sub_self,mul_zero,zero_add] at g
    exact Prod.ext (ep.trans eq.symm) (sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_left (sub_ne_zero.mpr hy)))
  have w : {p : Pt | D p a = D p b ∧ p.2=t}.Subsingleton := by
    rintro p ⟨hp,ep⟩ q ⟨hq,eq⟩
    have g := line_diff hp hq
    rw [ep,eq,sub_self,mul_zero,add_zero] at g
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_left (sub_ne_zero.mpr hx))) (ep.trans eq.symm)
  exact (v.finite.union w.finite).subset (by intro p; simp [and_or_left])

theorem triple_unique {a b c : Pt} (h : det a b c ≠ 0) :
    {p : Pt | D p a = D p b ∧ D p a = D p c}.Subsingleton := by
  rintro p ⟨hp,kp⟩ q ⟨hq,kq⟩
  have e := line_diff hp hq
  have f := line_diff kp kq
  have u : det a b c * (p.1-q.1) = 0 := by
    unfold det
    linear_combination (a.2-c.2)*e - (a.2-b.2)*f
  have v : det a b c * (p.2-q.2) = 0 := by
    unfold det
    linear_combination (a.1-b.1)*f - (a.1-c.1)*e
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_left h))
    (sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_left h))

theorem badLine (x : ℝ) {a b : Pt} (h : a.1 ≠ b.1) :
    {y : ℝ | det a b (x,y)=0}.Finite := by
  apply Set.Subsingleton.finite
  intro y hy z hz
  change det a b (x,y)=0 at hy
  change det a b (x,z)=0 at hz
  simp only [det] at hy hz
  have e : (a.1-b.1)*(y-z)=0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr h))
end Geometry
end Square11

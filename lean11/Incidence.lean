import Mathlib.Algebra.BigOperators.Fin
import Pulse
namespace Square11.Geometry.Scan
set_option maxHeartbeats 1400000
open Classical
noncomputable section
def count (b : Prop) : ℕ := if b then 1 else 0
def total (n : ℕ) (f : ℕ → Prop) :=
  ∑ i ∈ Finset.range n, count (Diff (f i) (f (i+1)))
def seen (n : ℕ) (f : ℕ → Prop) := ∃ i ≤ n, f i
theorem variation (n : ℕ) (f : ℕ → Prop)
    (conn : ∀ a t b, a≤t → t≤b → f a → f b → f t) :
    count (f 0) + total n f + count (f n) = 2*count (seen n f) := by
  induction n with
  | zero =>
    have h : seen 0 f ↔ f 0 := by simp [seen]
    simp [h,total,two_mul]
  | succ n ih =>
    have e : seen (n+1) f ↔ seen n f ∨ f (n+1) := by
      constructor
      · rintro ⟨i,l,q⟩
        rcases l.eq_or_lt with rfl|h
        · exact Or.inr q
        · exact Or.inl ⟨_,by omega,q⟩
      · rintro (⟨i,h,q⟩|q)
        · exact ⟨i,by omega,q⟩
        · exact ⟨_,le_rfl,q⟩
    have step : total (n+1) f = total n f + count (Diff (f n) (f (n+1))) :=
      Finset.sum_range_succ _ _
    rw [step]
    by_cases a : f n
    · have z : seen n f := ⟨_,le_rfl,a⟩
      by_cases b : f (n+1) <;> simp [count,e,Diff,a,b,z] at ih ⊢ <;> omega
    · by_cases b : f (n+1)
      · have z : ¬seen n f := by
          rintro ⟨i,m,t⟩
          exact a (conn i n (n+1) m (by omega) t b)
        have q : ¬ f 0 := fun j => z ⟨0,Nat.zero_le _,j⟩
        simp [count,e,Diff,a,b,z,q] at ih ⊢ <;> omega
      · simp [count,e,Diff,a,b] at ih ⊢;omega

variable {g : Diagram} {n : ℕ}
theorem incidence (q : Run g n) (e : Fin n → Event)
    (go : ∀ i : Fin n, Applies g (q.st i.val) (q.st (i.val+1)) (e i))
    (u v : Vtx) :
    count (Edge g (q.st 0).live u v) + (∑ i : Fin n, count (hits (e i) u v)) +
      count (Edge g (q.st n).live u v) =
      2*count (∃ k ≤ n, Edge g (q.st k).live u v) := by
  let f := fun k => Edge g (q.st k).live u v
  have E := variation n f (fun _ _ _ a b x y => q.edge a b x y)
  have N : total n f = ∑ i : Fin n, count (hits (e i) u v) := by
    unfold total
    rw [←Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun i _ => congrArg count (propext ((go i).change u v)))
  rw [N] at E
  exact E

theorem conservation (q : Run g n) (k : ℕ) (hk : k≤n) :
    (q.st k).b.card + (q.st k).d.card = (q.st 0).b.card + (q.st 0).d.card + k := by
  induction k with
  | zero => simp
  | succ i ih =>
    have h (s t : St) (e : Move g s t) : t.b.card+t.d.card = s.b.card+s.d.card+1 := by
      cases e with
      | enter m _ _ => simp only [Finset.card_insert_of_not_mem m];omega
      | leave _ m _ => simp only [Finset.card_insert_of_not_mem m];omega
    rw [h _ _ (q.step i hk),ih (by omega)];omega

theorem duration (q : SweepRun g n) :
    (q.st 0).live.card + n + (q.st n).live.card = 22 := by
  have t := conservation q.toRun n le_rfl
  have z := Finset.card_le_univ (q.st n).d
  simp only [St.live,q.done,q.init,Finset.card_sdiff (Finset.subset_univ _),Finset.sdiff_empty,
    Finset.card_empty,Finset.card_univ,Idx,Fintype.card_fin] at t z ⊢
  omega
#print axioms incidence
#print axioms duration
end
end Square11.Geometry.Scan

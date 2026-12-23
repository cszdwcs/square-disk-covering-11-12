import Vertical
namespace Square11.Geometry.Scan
open Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {g : Diagram} {n : ℕ} {i j a b d h : Idx} {s t : St} {e : Event}
def changeFee (a b : Idx) := count (a ≠ b)
theorem perStep (o : Order g) (ap : Applies g s t e)
    (la : OccL g s a) (lb : OccL g t b) (ra : OccR g s d) (rb : OccR g t h) :
    1 = changeFee a b + changeFee d h + count (middle e) := by
  have l := switchLeft o ap la lb
  have r := switchRight o ap ra rb
  have u : a ≠ b ↔ ∃ x, hits e (wall 0) (site x) := by
    simp only [←l,Diff]
    constructor
    · exact fun z => ⟨a,Or.inl ⟨rfl,z⟩⟩
    · rintro ⟨x,t⟩ eq;rw [eq] at t;tauto
  have v : d ≠ h ↔ ∃ x, hits e (site x) (wall 2) := by
    simp only [←r,Diff]
    constructor
    · exact fun z => ⟨d,Or.inl ⟨rfl,z⟩⟩
    · rintro ⟨x,t⟩ eq;rw [eq] at t;tauto
  unfold changeFee
  rw [propext u,propext v]
  obtain ⟨x,k,y⟩ := e
  have one := ap.one
  have we := ap.order.1
  have ea := ap.order.2
  cases x <;> cases y <;> simp [West,East,site] at one we ea
  all_goals simp [hits,Changed,site,wall,middle,count,we,ea]

theorem lenSteps {l : List Idx} (n : l.Nodup) :
    ((steps l).map fun z => changeFee z.1 z.2).sum = l.length-1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases l with
    | nil => rfl
    | cons j L =>
      obtain ⟨ni,ne⟩ := List.nodup_cons.mp n
      have e : i ≠ j := fun eq => ni (by simp [eq])
      rw [stepsC]
      change changeFee i j + ((steps (j::L)).map fun z => changeFee z.1 z.2).sum = _
      rw [ih ne]
      simp [changeFee,count,e,add_comm]

def budget (f : Frame g) := f.left.length+f.base.length+f.right.length+f.top.length

theorem areaCount {q : SweepRun g n} {f : Frame g} (h : Legal g) (t : Routed q f)
    (E : Fin n → Event) (ap : ∀ i : Fin n, Applies g (q.st i.val) (q.st (i.val+1)) (E i)) :
    (∑ i, count (middle (E i))) + budget f = 24 := by
  obtain ⟨ch,x,y,l,r,p,m⟩ := t
  have h1 := p changeFee (fun i => by simp [changeFee,count])
  have h2 := m changeFee (fun i => by simp [changeFee,count])
  rw [←Fin.sum_univ_eq_sum_range,Finset.sum_range_zero,zero_add,lenSteps (chain_mem f.l).2.2] at h1
  rw [←Fin.sum_univ_eq_sum_range,Finset.sum_range_zero,zero_add,lenSteps (chain_mem f.r).2.2] at h2
  have w := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => perStep (order h)
    (ap i) (l i.val) (l (i.val+1)) (r i.val) (r (i.val+1)))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,h1,h2] at w
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at w
  have z := duration q
  rw [←ch.2.2.1,←ch.2.2.2.1,List.toFinset_card_of_nodup (chain_mem f.d).2.2,
    List.toFinset_card_of_nodup (chain_mem f.t).2.2] at z
  have lpos := List.length_pos_of_mem (chain_mem f.l).1
  have rpos := List.length_pos_of_mem (chain_mem f.r).1
  unfold budget;omega

def rimCount (i j : Idx) (f : Frame g) :=
  lineCount i j f.left + lineCount i j f.base + lineCount i j f.right + lineCount i j f.top

theorem edgeCount {q : SweepRun g n} {f : Frame g} (h : Legal g) (t : Routed q f)
    (E : Fin n → Event) (ap : ∀ i : Fin n, Applies g (q.st i.val) (q.st (i.val+1)) (E i))
    (ord : g.lt i j) :
    rimCount i j f + (∑ k,fee i j (E k)) = 2*count (∃ k ≤ n, J g (q.st k).live i j) := by
  obtain ⟨ch,x,y,l,r,p,m⟩ := t
  have h1 := p (onEdge i j) (vanish ((order h).ne ord))
  have h2 := m (onEdge i j) (vanish ((order h).ne ord))
  rw [←Fin.sum_univ_eq_sum_range,Finset.sum_range_zero,zero_add] at h1 h2
  have w := Finset.sum_congr (s₁:=Finset.univ) rfl (fun k _ => splitFee (order h) ord
    (ap k) (l k.val) (l (k.val+1)) (r k.val) (r (k.val+1)))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,h1,h2] at w
  have inc := incidence q.toRun E ap (site i) (site j)
  rw [w] at inc
  unfold rimCount
  rw [horizontal (order h) f.hb ord,horizontal (order h) f.ht ord,ch.2.2.1,ch.2.2.2.1]
  unfold lineCount J at *
  linarith only [inc]
#print axioms areaCount
#print axioms edgeCount
end
end Square11.Geometry.Scan

import Budget
namespace Square11.Geometry.Scan
noncomputable section
open Classical
variable {g : Diagram} {n : ℕ} {i j a b : Idx} {s t : St} {e : Event}
set_option maxHeartbeats 1900000
def Appears (e : Event) (i : Idx) := e.x=site i ∨ e.i=i ∨ e.y=site i
def Includes (e : Event) (i j : Idx) := Appears e i ∧ Appears e j
def Internal (E : Fin n → Event) := Finset.univ.filter (fun i => middle (E i))

theorem matched (o : Order g) (h : Applies g s t e) (m : middle e)
    (l : g.lt i j) : Includes e i j ↔ hits e (site i) (site j) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := m
  have z := h.order
  unfold Between at z
  rw [ha,hb] at z
  have u : g.lt a e.i := z.1
  have v : g.lt e.i b := z.2
  have p := o.asym (o.trans _ _ _ u v)
  have q := o.asym u
  have r := o.asym v
  have w := o.ne l
  simp only [Includes,Appears,hits,Changed,ha,hb,site,Sum.inl.injEq]
  grind

theorem correctlyOrdered (o : Order g) (h : Applies g s t e)
    (m : hits e (site i) (site j)) : g.lt i j := by
  have z := h.order
  unfold Between at z
  rcases m with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · rw [←a,←b] at z;exact o.trans _ _ _ z.1 z.2
  · rw [←a] at z
    have k : j=e.i := Sum.inl.inj b
    rw [k];exact z.1
  · rw [←b] at z
    have k : i=e.i := Sum.inl.inj a
    rw [k];exact z.2

theorem rimSwap {f : Frame g} : rimCount i j f = rimCount j i f := by
  have e : onEdge i j = onEdge j i := by
    funext a b;unfold onEdge PairAt;rw [or_comm]
  unfold rimCount lineCount
  rw [e]

def useCount {n} (E : Fin n → Event) (T : Finset (Fin n)) (i j : Idx) :=
  ∑ k ∈ T, count (Includes (E k) i j)

theorem ecount {q : SweepRun g n} {f : Frame g} (h : Legal g) (t : Routed q f)
    (E : Fin n → Event) (ap : ∀ i : Fin n, Applies g (q.st i.val) (q.st (i.val+1)) (E i))
    (ne : i ≠ j) :
    let v := rimCount i j f + useCount E (Internal E) i j
    v=0 ∨ v=2 := by
  have go (a b : Idx) (ord : g.lt a b) :
      rimCount a b f + useCount E (Internal E) a b = 0 ∨
      rimCount a b f + useCount E (Internal E) a b = 2 := by
    have z := edgeCount h t E ap ord
    have u : useCount E (Internal E) a b = ∑ k, fee a b (E k) := by
      unfold useCount Internal
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro k _
      by_cases m : middle (E k)
      · simp only [m,if_true,fee,matched (order h) (ap k) m ord]
      · simp [m,fee]
    rw [u,z]
    unfold count;split <;> simp
  dsimp only
  rcases (order h).total i j ne with e|e
  · exact go _ _ e
  · have eq : useCount E (Internal E) i j = useCount E (Internal E) j i := by
      apply Finset.sum_congr rfl
      intro k _
      unfold Includes;rw [and_comm]
    rw [eq,rimSwap (i:=i) (j:=j)]
    exact go _ _ e

theorem exposed {q : SweepRun g n} (h : Legal g)
    (E : Fin n → Event) (ap : ∀ i : Fin n, Applies g (q.st i.val) (q.st (i.val+1)) (E i))
    (T : Finset (Fin n)) (sub : T ⊆ Internal E) (ne : T.Nonempty) :
    ∃ i j, i ≠ j ∧ useCount E T i j = 1 := by
  have ins (k) (a : k ∈ T) : middle (E k) := (Finset.mem_filter.mp (sub a)).2
  obtain ⟨i,j,k,m,v,f⟩ := uncancellable q.toRun E ap T ne ins
  have l := correctlyOrdered (order h) (ap k) v
  refine ⟨i,j,(order h).ne l,?_⟩
  unfold useCount
  rw [Finset.sum_eq_single k]
  · exact if_pos ((matched (order h) (ap k) (ins k m) l).mpr v)
  · intro a u b
    exact if_neg (fun w => b (f a u ((matched (order h) (ap a) (ins a u) l).mp w)))
  · exact fun d => (d m).elim

theorem budgetCount {q : SweepRun g n} {f : Frame g} (h : Legal g) (t : Routed q f)
    (E : Fin n → Event) (ap : ∀ i : Fin n, Applies g (q.st i.val) (q.st (i.val+1)) (E i)) :
    (Internal E).card + budget f = 24 := by
  have u : (Internal E).card = ∑ i, count (middle (E i)) := by
    unfold Internal count
    simp [Finset.sum_boole]
  rw [u];exact areaCount h t E ap

#print axioms ecount
#print axioms exposed
#print axioms budgetCount
end
end Square11.Geometry.Scan

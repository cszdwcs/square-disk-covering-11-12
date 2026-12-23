import Route
namespace Square11.Geometry.Scan
open Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {g : Diagram} {i j k a b : Idx} {l : List Idx} {s t : St} {e : Event}

def PairAt (i j x y : Idx) := (x=i ∧ y=j) ∨ (x=j ∧ y=i)
def onEdge (i j x y : Idx) := count (PairAt i j x y)
def lineCount (i j : Idx) (l : List Idx) :=
  ((steps l).map (fun v => onEdge i j v.1 v.2)).sum
theorem vanish (n : i ≠ j) (a : Idx) : onEdge i j a a = 0 := by
  have h : ¬PairAt i j a a := by
    rintro (⟨rfl,e⟩|⟨rfl,e⟩) <;> exact n (by first | exact e | exact e.symm)
  exact if_neg h

theorem orderEdge (o : Order g) (p : l.Pairwise g.lt) (m : (a,b) ∈ steps l) :
    a ∈ l ∧ b ∈ l ∧ g.lt a b := by
  induction l with
  | nil => simp [steps] at m
  | cons i l ih =>
    rw [stepsC,List.mem_append] at m
    rw [List.pairwise_cons] at p
    rcases m with f|f
    · cases l with
      | nil => contradiction
      | cons j l =>
        change (a,b) ∈ [(i,j)] at f
        simp at f
        rw [f.1,f.2]
        exact ⟨by simp,by simp,p.1 j (by simp)⟩
    · obtain ⟨u,v,w⟩ := ih p.2 f
      exact ⟨List.mem_cons_of_mem _ u,List.mem_cons_of_mem _ v,w⟩

theorem horizontal (o : Order g) (p : l.Pairwise g.lt) (ord : g.lt i j) :
    lineCount i j l = count (J g l.toFinset i j) := by
  induction l with
  | nil => simp [lineCount,steps,count,J,Edge,site]
  | cons a l ih =>
    rw [List.pairwise_cons] at p
    have na : a ∉ l := fun e => o.ir a (p.1 _ e)
    have inc : ∀ x ∈ l.toFinset, g.lt a x := fun x m => p.1 _ (List.mem_toFinset.mp m)
    have eq : J g (a::l).toFinset i j ↔
        (a=i ∧ l.head?=some j) ∨ J g l.toFinset i j := by
      rw [List.toFinset_cons]
      constructor
      · intro h
        have m := h.1
        have n := h.2.1
        change i ∈ insert a l.toFinset at m
        change j ∈ insert a l.toFinset at n
        have nj : j ≠ a := by
          rintro rfl
          rcases Finset.mem_insert.mp m with rfl|u
          · exact o.ir _ ord
          · exact o.asym ord (inc _ u)
        have v := (Finset.mem_insert.mp n).resolve_left nj
        rcases Finset.mem_insert.mp m with e|u
        · left; subst a
          refine ⟨rfl,?_⟩
          cases l with
          | nil => simp at v
          | cons b bs =>
            have z := List.mem_toFinset.mp v
            rcases List.mem_cons.mp z with rfl|t
            · rfl
            · exact False.elim (h.2.2.2 b (Finset.mem_insert_of_mem (by simp))
                (p.1 b (by simp)) ((List.pairwise_cons.mp p.2).1 j t))
        · exact Or.inr ⟨u,v,ord,fun x m => h.2.2.2 x (Finset.mem_insert_of_mem m)⟩
      · rintro (⟨rfl,e⟩|h)
        · cases l with
          | nil => contradiction
          | cons b bs =>
            have m : b=j := Option.some.inj e
            subst b
            refine ⟨by simp,by simp,ord,?_⟩
            intro k mk x y
            simp at mk
            rcases mk with rfl|rfl|v
            · exact o.ir _ x
            · exact o.ir _ y
            · exact o.asym y ((List.pairwise_cons.mp p.2).1 k v)
        · refine ⟨Finset.mem_insert_of_mem h.1,Finset.mem_insert_of_mem h.2.1,ord,?_⟩
          intro k mk x y
          rcases Finset.mem_insert.mp mk with rfl|v
          · exact o.asym x (inc _ h.1)
          · exact h.2.2.2 k v x y
    have e : lineCount i j (a::l) = count (a=i ∧ l.head?=some j) + lineCount i j l := by
      cases l with
      | nil => simp [lineCount,count,steps]
      | cons b bs =>
        have g : ¬ (a=j ∧ b=i) := by
          rintro ⟨rfl,rfl⟩
          exact o.asym ord (p.1 _ (by simp))
        simp only [lineCount,stepsC,List.map_append,List.sum_append,List.map_cons,List.map_nil,
          List.sum_cons,List.sum_nil,add_zero,List.head?_cons,Option.some.injEq,onEdge,PairAt,g,or_false]
    rw [e,ih p.2,eq]
    by_cases m : a=i ∧ l.head?=some j
    · have z : ¬J g l.toFinset i j :=
        fun t => na (m.1.symm ▸ List.mem_toFinset.mp t.1)
      simp [count,m,z]
    · simp [count,m]
#print axioms horizontal
end
end Square11.Geometry.Scan

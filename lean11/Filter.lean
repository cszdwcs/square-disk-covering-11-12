import Code
namespace Square11.Geometry.Scan
set_option maxHeartbeats 1000000
abbrev Pair := Fin 11 × Fin 11
def west (u : Pair) := row 0 3 4 u.1
def east (u : Pair) := row 1 2 6 u.2
def south (v : Pair) := row 0 1 5 v.1
def north (v : Pair) := row 3 2 7 v.2
def Short (p : Pair) :=
  !((mid 0 9 10 p.1).contains 9 && (mid 0 9 10 p.2).contains 9 ||
    (mid 0 9 10 p.1).contains 10 && (mid 0 9 10 p.2).contains 10)
def steps : List Idx → List (Idx × Idx)
| [] => []
| i::l => (match l with | [] => [] | j::_ => [(i,j)]) ++ steps l
theorem stepsC (i : Idx) (l : List Idx) : steps (i::l) =
   (match l with | [] => [] | j::_ => [(i,j)]) ++ steps l := by cases l <;> rfl
def avoidEdge (X Y : List Idx) (p : Idx × Idx) : Bool :=
  !(X.contains p.1 && Y.contains p.2 || X.contains p.2 && Y.contains p.1)
def avoidList (X Y l : List Idx) := (steps l).all (avoidEdge X Y)
def validPair (u v : Pair) :=
  avoidList (west u) (east u) (south v) &&
  avoidList (west u) (east u) (north v) &&
  avoidList (south v) (north v) (west u) &&
  avoidList (south v) (north v) (east u)

variable {g : Diagram} {a b i j : Idx} {w : Fin 4} {l : List Idx} {f : Frame g}
theorem firstEl (c : Chain g w a b l) : ∃ t, l=a::t := by
  cases c <;> exact ⟨_,rfl⟩

theorem stepsOK (h : Legal g) (c : Chain g w a b l)
    (e : (i,j) ∈ steps l) : g.link (site i) (site j) := by
  induction c with
  | one => simp [steps] at e
  | @cons a m b l d f c ih =>
    rw [stepsC,List.mem_append] at e
    rcases e with u|u
    · obtain ⟨t,rfl⟩ := firstEl c
      change (i,j) ∈ [(a,m)] at u
      simp at u
      rw [u.1,u.2]
      exact (links h f).1
    · exact ih u

theorem stepMap (p : Idx → Idx) (l : List Idx) :
    steps (l.map p) = (steps l).map (fun z => (p z.1,p z.2)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,stepsC,stepsC,List.map_append,ih]
    cases l <;> rfl

def Tags (g : Diagram) (σ : Idx ≃ Idx) (w : Fin 4) (X : List Idx) :=
  ∀ i ∈ X, Hits g (σ i) w

theorem pairOK {σ : Idx ≃ Idx} {s t : Fin 4} {X Y : List Idx}
    (h : Legal g) (d : Tags g σ s X) (r : Tags g σ t Y)
    (sep : ∀ i j, (i=j ∨ g.link (site i) (site j)) → Hits g i s → ¬Hits g j t)
    (c : Chain g w a b (l.map σ)) : avoidList X Y l = true := by
  apply List.all_eq_true.mpr
  rintro ⟨i,j⟩ e
  have u : (σ i,σ j) ∈ steps (l.map σ) := by
    rw [stepMap]; exact List.mem_map.mpr ⟨(i,j),e,rfl⟩
  have z := stepsOK h c u
  have a1 (m : i ∈ X) : j ∉ Y := fun n => sep _ _ (Or.inr z) (d i m) (r j n)
  have a2 (m : j ∈ X) : i ∉ Y := fun n => sep _ _ (Or.inr (sym h z)) (d j m) (r i n)
  simp [avoidEdge]
  exact ⟨imp_iff_not_or.mp a1,imp_iff_not_or.mp a2⟩

theorem tagList {σ : Idx ≃ Idx} (h : Legal g)
    (c : Chain g w a b (l.map σ)) (m : Hits g b w) : Tags g σ w l :=
  fun _ t => chainTouch h c m (List.mem_map.mpr ⟨_,t,rfl⟩)

theorem shortOK {σ : Idx ≃ Idx} {s t : Fin 4} {i j k r v z : Idx} {p : Pair}
    (d : Tags g σ s (row i j k p.1)) (e : Tags g σ t (row r v z p.2))
    (sep : ∀ a b, (a=b ∨ g.link (site a) (site b)) → Hits g a s → ¬Hits g b t) :
    Short p = true := by
  have trivialSub (b : Idx) (hb : b=9 ∨ b=10) (y : Idx) (j : Fin 11)
      (m : b ∈ mid 0 9 10 j) : b ∈ mid y 9 10 j := by
    rcases hb with rfl|rfl <;> fin_cases j <;> simp [mid] at m ⊢ <;> first | contradiction | decide | tauto
  have notBoth (a : Idx) (m : a=9 ∨ a=10) (u : a ∈ mid 0 9 10 p.1) :
      a ∉ mid 0 9 10 p.2 := by
    intro f
    exact sep _ _ (Or.inl rfl)
      (d a (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (trivialSub a m k _ u)))))
      (e a (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (trivialSub a m z _ f)))))
  simp [Short]
  exact ⟨imp_iff_not_or.mp (notBoth 9 (Or.inl rfl)),imp_iff_not_or.mp (notBoth 10 (Or.inr rfl))⟩

theorem codeFilter {σ : Idx ≃ Idx} {a : Code} (h : Legal g) (d : Codes f σ a) :
    Short (a.left,a.right) = true ∧ Short (a.base,a.top) = true ∧
    validPair (a.left,a.right) (a.base,a.top) = true := by
  have l := f.l
  have b := f.d
  have r := f.r
  have t := f.t
  rw [d.1] at l
  rw [d.2.1] at b
  rw [d.2.2.1] at r
  rw [d.2.2.2] at t
  have L := tagList h l (sym h (links h f.cd).1)
  have B := tagList h b (links h f.cb).2.2
  have R := tagList h r (links h f.cc).1
  have T := tagList h t (links h f.cc).2.2
  refine ⟨shortOK (p:=(a.left,a.right)) L R (sepH h),
      shortOK (p:=(a.base,a.top)) B T (sepV h),?_⟩
  unfold validPair
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨⟨pairOK h L R (sepH h) b,pairOK h L R (sepH h) t⟩,
      pairOK h B T (sepV h) l⟩,pairOK h B T (sepV h) r⟩
#print axioms codeFilter
end Square11.Geometry.Scan

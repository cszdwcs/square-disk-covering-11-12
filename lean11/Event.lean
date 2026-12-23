import Front
namespace Square11.Geometry
set_option maxHeartbeats 900000
variable {c : Config}
abbrev State := Finset Idx
structure Slice (l : Life c) (t : ℝ) (b d : State) : Prop where
  lo : 0 ≤ t
  hi : t ≤ 1
  born : ∀ i ∈ b, l.start i ≤ t
  wait : ∀ i ∉ b, t ≤ l.start i ∧ 0 < l.start i
  gone : ∀ i ∈ d, l.stop i ≤ t ∧ l.stop i < 1
  stay : ∀ i ∉ d, t ≤ l.stop i

variable {l : Life c} {t : ℝ} {b d : State}
theorem Slice.front (q : Slice l t b d) (cl : Clean c 11) : Front c t (b \ d) := by
  refine ⟨q.lo,q.hi,?_,?_⟩
  · intro i hi
    rw [Finset.mem_sdiff] at hi
    exact (l.alive i t).mpr ⟨q.born i hi.1,q.stay i hi.2⟩
  · intro i hi
    rw [Finset.mem_sdiff]
    have e := thinEnds cl l hi
    constructor
    · by_contra f
      have w := q.wait i f
      obtain ⟨x,y,xy,xp,yp⟩ := hi
      have a := ((l.alive i t).mp ⟨x,xp⟩).1
      exact (not_lt_of_ge w.1) (e.1 (lt_of_lt_of_le w.2 a))
    · intro f
      have w := q.gone i f
      obtain ⟨x,y,xy,xp,yp⟩ := hi
      have a := ((l.alive i t).mp ⟨x,xp⟩).2
      exact (not_lt_of_ge w.1) (e.2 (lt_of_le_of_lt a w.2))

noncomputable def beginAt (l : Life c) : State := Finset.univ.filter (fun i => l.start i = 0)
noncomputable def endAt (l : Life c) : State := Finset.univ.filter (fun i => l.stop i = 1)
theorem beginSlice (l : Life c) : Slice l 0 (beginAt l) ∅ := by
  constructor
  · exact le_rfl
  · norm_num
  · intro i hi; simp [beginAt] at hi;exact hi.le
  · intro i hi; simp [beginAt] at hi
    exact ⟨(l.valid i).1,lt_of_le_of_ne (l.valid i).1 (Ne.symm hi)⟩
  · simp
  · intro i _; exact (l.valid i).1.trans (l.valid i).2.1

theorem endFront (l : Life c) : Front c 1 (endAt l) := by
  refine ⟨by norm_num, le_rfl,?_,?_⟩
  · intro i hi; simp [endAt] at hi
    exact (l.alive i 1).mpr ⟨(l.valid i).2.1.trans hi.le,hi.ge⟩
  · rintro i ⟨x,y,_,u,_⟩
    simp [endAt]
    exact le_antisymm (l.valid i).2.2 ((l.alive i 1).mp ⟨x,u⟩).2

def Pending (l : Life c) (b d : State) (i : Idx) := i ∉ b ∨ (i ∉ d ∧ l.stop i < 1)
noncomputable def atHeight (l : Life c) (b : State) (i : Idx) :=
  if i ∈ b then l.stop i else l.start i

theorem complete (q : Slice l t b d) (no : ¬ ∃ i, Pending l b d i) :
    b \ d = endAt l := by
  ext i; simp only [Finset.mem_sdiff,endAt,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨_,h⟩
    exact (l.valid i).2.2.eq_or_lt.resolve_right (fun lt => no ⟨i,Or.inr ⟨h,lt⟩⟩)
  · intro h
    exact ⟨by by_contra e;exact no ⟨i,Or.inl e⟩,fun e => (q.gone i e).2.ne h⟩

theorem nextHeight (q : Slice l t b d) (cl : Clean c 11) (hn : ∃ i, Pending l b d i) :
    ∃ i, Pending l b d i ∧ Slice l (atHeight l b i) b d ∧
      0 < atHeight l b i ∧ atHeight l b i < 1 := by
  classical
  let P := Finset.univ.filter (Pending l b d)
  have hP : P.Nonempty := by obtain ⟨i,h⟩ := hn;exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  obtain ⟨i,u,e⟩ := Finset.exists_min_image P (atHeight l b) hP
  have w := (Finset.mem_filter.mp u).2
  have time : t ≤ atHeight l b i ∧ 0 < atHeight l b i ∧ atHeight l b i < 1 := by
    unfold atHeight
    split
    next hi =>
      obtain ⟨n,h⟩ := Or.resolve_left w (not_not.mpr hi)
      exact ⟨q.stay i n, lt_of_le_of_lt (l.valid i).1 (proper cl l i),h⟩
    next hi =>
      have r := q.wait i hi
      exact ⟨r.1,r.2,lt_of_lt_of_le (proper cl l i) (l.valid i).2.2⟩
  have wait : ∀ j ∉ b, atHeight l b i ≤ l.start j ∧ 0 < l.start j := by
    intro j hj
    have v := e j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl hj⟩)
    unfold atHeight at v
    rw [if_neg hj] at v
    exact ⟨v,(q.wait j hj).2⟩
  refine ⟨i,w,⟨time.2.1.le,time.2.2.le,fun j h => (q.born j h).trans time.1,wait,
    fun j h => ⟨(q.gone j h).1.trans time.1,(q.gone j h).2⟩,?_⟩,time.2⟩
  intro j hj
  by_cases g : j ∈ b
  · rcases (l.valid j).2.2.eq_or_lt with eq|lt
    · exact time.2.2.le.trans eq.ge
    · have v := e j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨hj,lt⟩⟩)
      unfold atHeight at v
      rw [if_pos g] at v
      exact v
  · exact (wait j g).1.trans (l.valid j).2.1
#print axioms nextHeight
end Square11.Geometry

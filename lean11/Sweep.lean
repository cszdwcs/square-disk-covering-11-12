import Event
namespace Square11.Geometry
set_option maxHeartbeats 1300000
variable {c : Config} {t : ℝ} {l : Life c} {b d : State}
def Rim (c : Config) (S : State) (t : ℝ) :=
  S.Nonempty ∧
  (∀ i, First c S i → Cell c i (0,t)) ∧
  (∀ i, Last c S i → Cell c i (1,t)) ∧
  ∀ i j, Next c S i j → ∃ x, Cell c i (x,t) ∧ Cell c j (x,t)

def Joint (c : Config) (S : State) (i : Idx) :=
  ∃ p : Pt, Cell c i p ∧
  (First c S i → p.1=0) ∧ (Last c S i → p.1=1) ∧
  ∀ j, Next c S i j ∨ Next c S j i → Cell c j p

theorem rim {S : State} (cl : Clean c 11) (a : Front c t S) : Rim c S t := by
  obtain ⟨i,h,_⟩ := a.covers 0 le_rfl (by norm_num)
  exact ⟨⟨i,h⟩,fun _ z => a.left cl z,fun _ z => a.right cl z,fun _ _ z => a.adj cl z⟩
theorem joint {S : State} (cl : Clean c 11) (a : Front c t S) (i : Idx)
    (m : i ∈ S) (h : ¬ Wide c i t) : Joint c S i := by
  obtain ⟨x,hx⟩ := a.live i m
  have u (y : ℝ) (hy : Cell c i (y,t)) : x=y := by
    rcases lt_trichotomy x y with e|e|e
    · exact (h ⟨x,y,e,hx,hy⟩).elim
    · exact e
    · exact (h ⟨y,x,e,hy,hx⟩).elim
  refine ⟨(x,t),hx,fun e => u _ (a.left cl e),fun e => u _ (a.right cl e),?_⟩
  rintro j (e|e)
  · obtain ⟨y,h1,h2⟩ := a.adj cl e
    rwa [u y h1]
  · obtain ⟨y,h1,h2⟩ := a.adj cl e
    rwa [u y h2]

inductive Trace (l : Life c) : State → State → Nat → Prop where
| done {b d} : b = Finset.univ → (∃ t, Slice l t b d) → Rim c (b \ d) 1 → Trace l b d 0
| birth {b d i k} : i ∉ b → i ∉ d → (∃ t, Slice l t b d) → Joint c (insert i b \ d) i →
    Trace l (insert i b) d k → Trace l b d (k+1)
| death {b d i k} : i ∈ b → i ∉ d → (∃ t, Slice l t b d) → Joint c (b \ d) i →
    Trace l b (insert i d) k → Trace l b d (k+1)

theorem sweep (cl : Clean c 11) (q : Slice l t b d) (fuel : ℕ)
    (hf : 22 ≤ fuel + b.card + d.card) :
    ∃ k, k ≤ fuel ∧ Trace l b d k := by
  induction fuel using Nat.strong_induction_on generalizing b d t with
  | h fuel ih =>
    by_cases hn : ∃ i, Pending l b d i
    · obtain ⟨i,u,g,lo,hi⟩ := nextHeight q cl hn
      have bnd (s : State) : s.card ≤ 11 := by
        have a := Finset.card_le_univ s
        simpa [Idx] using a
      have bi := bnd b
      have di := bnd d
      by_cases ib : i ∈ b
      · obtain ⟨no,w⟩ := Or.resolve_left u (not_not.mpr ib)
        rw [atHeight,if_pos ib] at g lo hi
        have eq := Finset.card_insert_of_not_mem no
        have big := bnd (insert i d)
        have pos : 0 < fuel := by omega
        have ng : Slice l (l.stop i) b (insert i d) := by
          refine ⟨g.lo,g.hi,g.born,g.wait,?_,?_⟩
          · intro j hj
            rcases Finset.mem_insert.mp hj with e|e
            · subst j;exact ⟨le_rfl,w⟩
            · exact g.gone j e
          · intro j hj
            exact g.stay j (fun e => hj (Finset.mem_insert_of_mem e))
        have J := joint cl (g.front cl) i (Finset.mem_sdiff.mpr ⟨ib,no⟩)
          (fun wide => (lt_irrefl _ ((thinEnds cl l wide).2 hi)))
        obtain ⟨k,hk,tr⟩ := ih (fuel-1) (by omega) ng (by omega)
        exact ⟨k+1,by omega,Trace.death ib no ⟨_,q⟩ J tr⟩
      · rw [atHeight,if_neg ib] at g lo hi
        have no : i ∉ d := fun e => (not_lt_of_ge (g.gone i e).1) (proper cl l i)
        have eq := Finset.card_insert_of_not_mem ib
        have big := bnd (insert i b)
        have pos : 0 < fuel := by omega
        have ng : Slice l (l.start i) (insert i b) d := by
          refine ⟨g.lo,g.hi,?_,?_,g.gone,g.stay⟩
          · intro j hj
            rcases Finset.mem_insert.mp hj with e|e
            · subst j;exact le_rfl
            · exact g.born j e
          · intro j hj
            exact g.wait j (fun e => hj (Finset.mem_insert_of_mem e))
        have J := joint cl (ng.front cl) i (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,no⟩)
          (fun wide => (lt_irrefl _ ((thinEnds cl l wide).1 lo)))
        obtain ⟨k,hk,tr⟩ := ih (fuel-1) (by omega) ng (by omega)
        exact ⟨k+1,by omega,Trace.birth ib no ⟨_,q⟩ J tr⟩
    · have hb : b = Finset.univ := Finset.eq_univ_of_forall (fun i => Classical.byContradiction (fun h => hn ⟨i,Or.inl h⟩))
      exact ⟨0,Nat.zero_le _,Trace.done hb ⟨_,q⟩ (by rw [complete q hn]; exact rim cl (endFront l))⟩

def HasTrace (c : Config) : Prop :=
  ∃ l : Life c, ∃ b : State, Rim c b 0 ∧ ∃ k : ℕ, k ≤ 22 ∧ Trace l b ∅ k
theorem finite_sweep (cl : Clean c 11) : HasTrace c := by
  obtain ⟨l⟩ := lifetimes cl
  have h := (beginSlice l).front cl
  rw [Finset.sdiff_empty] at h
  exact ⟨l,beginAt l,rim cl h,sweep cl (beginSlice l) 22 (by omega)⟩

theorem continuous_to_trace (c : Config) (r s : ℝ) (hc : Cover c r)
    (h : r < s) (hs : s < 1/4) :
    ∃ b : Config, Clean b 11 ∧ Cover b s ∧ HasTrace b ∧
      ∀ i p, Q p → D p (b i) ≤ (s-r)^2+2*(s-r)*2+D p (c i) := by
  obtain ⟨b,cl,cv,near⟩ := cleanCover c r s hc h hs
  exact ⟨b,cl,cv,finite_sweep cl,near⟩
#print axioms continuous_to_trace
end Square11.Geometry

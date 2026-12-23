import Chrono
namespace Square11.Geometry.Scan
set_option maxHeartbeats 10000000
set_option maxRecDepth 50000
def forward (i : Idx) := (i==5 || i==7 || i==8)
def agree (i j : Idx) (same : Bool) :=
  !(decide (5 ≤ i.val) && decide (5 ≤ j.val)) || ((forward i == forward j) == same)
def uncross (v : Pair × Pair) :=
  agree v.1.1 v.2.1 true && agree v.1.1 v.2.2 false &&
  agree v.1.2 v.2.1 false && agree v.1.2 v.2.2 true

def Ordered (R : Idx → Idx → Prop) (σ : Idx ≃ Idx) (i : Idx) :=
  5 ≤ i.val → if forward i then R (σ 9) (σ 10) else R (σ 10) (σ 9)
theorem orderMid {R : Idx → Idx → Prop} {u v d : Idx} {σ : Idx ≃ Idx} (i : Idx)
    (h : ((row u v d i).map σ).Pairwise R) : Ordered R σ i := by
  intro z
  fin_cases i <;> simp [forward,row,mid,List.pairwise_cons] at z h ⊢ <;> tauto

theorem agreement {R B : Idx → Idx → Prop} {σ : Idx ≃ Idx} {i j : Idx} (flag : Bool)
    (x : Ordered R σ i) (y : Ordered B σ j)
    (ok : ∀ a b, (R a b ∧ B b a → flag = false) ∧ (R a b ∧ B a b → flag = true)) :
    agree i j flag = true := by
  unfold agree
  by_cases hi : 5 ≤ i.val
  · by_cases hj : 5 ≤ j.val
    · specialize x hi;specialize y hj
      cases h1 : forward i <;> cases h2 : forward j <;> simp [hi,hj,h1,h2] at x y ⊢
      · exact ((ok _ _).2 ⟨x,y⟩)
      · exact ((ok _ _).1 ⟨x,y⟩)
      · exact ((ok _ _).1 ⟨x,y⟩)
      · exact ((ok _ _).2 ⟨x,y⟩)
    · simp [hj]
  · simp [hi]

variable {g : Diagram} {n : ℕ} {q : SweepRun g n} {f : Frame g} {σ : Idx ≃ Idx} {c : Code}

theorem compatible (t : Chrono q f) (m : Codes f σ c) :
    uncross ((c.left,c.right),(c.base,c.top)) = true := by
  have l := t.1
  have r := t.2.1
  have b := f.hb
  have u := f.ht
  -- horizontal relations include the membership of both labels
  have both (L : List Idx) (S : State) (ord : L.Pairwise g.lt) (eq : L.toFinset=S) :
      L.Pairwise (fun i j => g.lt i j ∧ i ∈ S ∧ j ∈ S) := by
    subst S
    apply List.pairwise_iff_forall_sublist.mpr
    intro i j h
    exact ⟨List.pairwise_iff_forall_sublist.mp ord h, List.mem_toFinset.mpr (h.subset (by simp)),
      List.mem_toFinset.mpr (h.subset (by simp))⟩
  have B := both _ _ b t.2.2.1
  have T := both _ _ u t.2.2.2.1
  rw [m.1] at l
  rw [m.2.2.1] at r
  rw [m.2.1] at B
  rw [m.2.2.2] at T
  have L := orderMid _ l
  have R := orderMid _ r
  have A := orderMid _ B
  have D := orderMid _ T
  unfold uncross
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨agreement true L A ?_,agreement false L D ?_⟩,agreement false R A ?_⟩,agreement true R D ?_⟩
  · intro i j
    refine ⟨?_,fun _ => rfl⟩
    rintro ⟨⟨x,y,xy,_,a,b⟩,lt,h,_⟩
    exact (left_veto (q.mono (Nat.zero_le x)) (q.mono xy.le) lt h b.2.1 a).elim
  · intro i j
    refine ⟨fun _ => rfl,?_⟩
    rintro ⟨⟨x,y,xy,yn,a,b⟩,lt,h,_⟩
    exact (left_veto (q.mono xy.le) (q.mono yn) lt a.2.1 h b).elim
  · intro i j
    refine ⟨fun _ => rfl,?_⟩
    rintro ⟨⟨x,y,xy,_,a,b⟩,lt,_,h⟩
    exact (right_veto (q.mono (Nat.zero_le x)) (q.mono xy.le) lt h b.2.1 a).elim
  · intro i j
    refine ⟨?_,fun _ => rfl⟩
    rintro ⟨⟨x,y,xy,yn,a,b⟩,lt,_,h⟩
    exact (right_veto (q.mono xy.le) (q.mono yn) lt a.2.1 h b).elim
def seeds := raw.filter uncross
theorem seedCount : seeds.length=213 := by decide +kernel
theorem initial (h : Legal g) :
    ∃ n ≤ 22, ∃ q : SweepRun g n, ∃ f : Frame g, Chrono q f ∧
    ∃ p ∈ seeds, ∃ σ, Codes f σ (DecodePair p) := by
  obtain ⟨n,v,⟨q⟩⟩ := timed h
  obtain ⟨f,e⟩ := chrono h q
  obtain ⟨σ,c,d⟩ := encode h f
  obtain ⟨l,r,k⟩ := codeFilter h d
  exact ⟨n,v,q,f,e,_,List.mem_filter.mpr ⟨tested _ _ l r k,compatible e d⟩,σ,d⟩
#print axioms seedCount
#print axioms initial
end Square11.Geometry.Scan

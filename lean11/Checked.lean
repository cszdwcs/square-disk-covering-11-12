import Success
namespace Square11.Geometry.Scan
noncomputable section
open Classical
set_option maxHeartbeats 1800000
variable {g : Diagram} {n : ℕ} {E : Fin n → Event} {f : Frame g}
variable {a b c i j k : Idx}
variable {T : Finset (Fin n)} {π : Idx ≃ Idx} {s : Board}
open Engine
variable {y : Mask} {r : Rows}

theorem accepted (a : Certified r s) : Search (Certified r) s := by
  have z := canSearch s
  induction z with
  | stop cl _ => exact .stop cl (fun _ => a)
  | @split s i j ne o _ ih =>
    apply Search.split ne o
    intro m k w
    apply ih m k w
    intro G h b p
    exact a _ h b (fun _ _ _ e => p _ _ _ (Or.inl e))

def Claim (r : Rows) (s : Board) : Option (ℕ × ℕ × ℕ) → Prop
  | none => Search (Certified r) s
  | some (a,b,v) => ∀ (i j k : Idx), i.val=a → j.val=b → i ≠ j → s.load i j=1 →
      Allowed s i j k → v.testBit k.val=true → Search (Certified r) (s.push i j k)

theorem checkedPlan (p : Plan) (u : Option (ℕ × ℕ × ℕ)) (t : Tracks s y)
    (f : Records s y r) (q : NoDiag y) (ok : check lookup p y u=true) : Claim r s u := by
  induction p generalizing s y u with
  | nil =>
    cases u with
    | none =>
      simp only [check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
      apply Search.stop
      · intro i j n e
        have m := (t.live i j n).mpr e
        simp [bitAt,ok.1] at m
      · intro terminal
        have hn := t.fuel.trans terminal.1
        have hm := terminal.2.1
        have := t.cap
        rcases ok.2 with h|h
        · simp [hn] at h
        · omega
    | some z =>
      obtain ⟨a,b,v⟩ := z
      simp only [check,beq_iff_eq] at ok
      intro i j k x z ne e w u
      simp [ok] at u
  | win z a b =>
    cases u with
    | none => exact accepted (success f q (z:=z) (p:=a) (t:=b) ok)
    | some z => obtain ⟨_,_,_⟩ := z; simp [check] at ok
  | fork a b p ih =>
    cases u with
    | some z => obtain ⟨_,_,_⟩ := z; simp [check] at ok
    | none =>
      simp only [check,pivot,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at ok
      obtain ⟨⟨⟨l,h⟩,e⟩,z⟩ := ok
      let i : Idx := ⟨a,by omega⟩
      let j : Idx := ⟨b,h⟩
      have ne : i ≠ j := fun w => (ne_of_lt l) (congrArg Fin.val w)
      have one := (t.live i j ne).mp e
      apply Search.split ne one
      intro pos k w
      have sub := z.resolve_left (by rw [t.fuel];omega)
      exact ih _ t f q sub i j k rfl rfl ne one w ((t.optionsOK).mpr w)
  | more c p rest ia ib =>
    cases u with
    | none => simp [check] at ok
    | some z =>
      obtain ⟨a,b,v⟩ := z
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
      intro i j k x z ne one w m
      subst a;subst b
      by_cases eq : k.val=c
      · subst c
        exact ia none (t.push ne one w) f.push (q.push ne w) ok.1.2
      · apply ib _ t f q ok.2 i j k rfl rfl ne one w
        simp [Nat.testBit_xor,Nat.testBit_two_pow,Ne.symm eq,m]
#print axioms checkedPlan
end
end Square11.Geometry.Scan

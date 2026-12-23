import Full
namespace Engine
abbrev Cuts := List (Mask × Plan)
def same (s t : Mask) :=
  s.o==t.o && s.d==t.d && s.f==t.f && s.m==t.m && s.n==t.n
def graft (xs : Cuts) : Plan → Plan
 | .win z p r => if p=0 then ((xs[z]?).map Prod.snd).getD .nil else .win z p r
 | .fork i j a => .fork i j (graft xs a)
 | .more k a b => .more k (graft xs a) (graft xs b)
 | .nil => .nil
def top (xs : Cuts) : Plan → Mask → Option (Nat × Nat × Nat) → Bool
 | .nil,s,none => (s.o == 0) && (!(s.n == 0) || decide (s.m < 11))
 | .nil,_,some (_,_,v) => v == 0
 | .win z p r,s,none => if p=0 then ((xs[z]?).map (fun x => same s x.1)).getD false
     else leaf s.f (lookup z) p r
 | .fork i j t,s,none => pivot s i j && ((s.n == 0) || top xs t s (some (i,j,options s i j)))
 | .more k a b,s,some (i,j,v) => decide (k < 11) && v.testBit k &&
      top xs a (push s i j k) none && top xs b s (some (i,j,v ^^^ 2^k))
 | _,_,_ => false

def Good : Cuts → Prop
 | [] => True
 | (s,p)::xs => check lookup p s none=true ∧ Good xs
theorem extract {xs : Cuts} (g : Good xs) {z : Nat} {s p} (m : xs[z]?=some (s,p)) :
    check lookup p s none=true := by
  induction xs generalizing z with
  | nil => simp at m
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [Good] at g
    cases z with
    | zero =>
      simp at m
      exact m.1 ▸ m.2 ▸ g.1
    | succ z => exact ih g.2 m
theorem glue {xs : Cuts} (g : Good xs) (p : Plan) (s : Mask) (u) (h : top xs p s u=true) :
    check lookup (graft xs p) s u=true := by
  induction p generalizing s u with
  | nil => cases u <;> exact h
  | win z p r =>
    cases u with
    | some => simp [top] at h
    | none =>
      by_cases w : p=0
      · simp only [top,graft,if_pos w] at h ⊢
        cases e : xs[z]? with
        | none => simp [e] at h
        | some x =>
          obtain ⟨t,b⟩ := x
          have eq : s=t := by
            cases s;cases t;simp [e,same] at h;simp [h]
          subst s
          exact extract g e
      · simpa only [graft,check,top,if_neg w] using h
  | fork i j a ih =>
    cases u <;> simp [graft,top,check] at h ⊢
    exact ⟨h.1,Or.imp_right (ih _ _) h.2⟩
  | more k a b ia ib =>
    cases u with
    | none => simp [top] at h
    | some v =>
      obtain ⟨i,j,v⟩ := v
      simp only [top,check,graft,Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1,ia _ _ h.1.2⟩,ib _ _ h.2⟩
#print axioms glue
end Engine

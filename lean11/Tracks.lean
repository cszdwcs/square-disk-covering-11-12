import Pull
import Engine
namespace Square11.Geometry.Scan
noncomputable section
open Classical
set_option maxHeartbeats 1800000
variable {g : Diagram} {n : ℕ} {E : Fin n → Event} {f : Frame g}
variable {a b c i j k : Idx}
variable {T : Finset (Fin n)} {π : Idx ≃ Idx} {s : Board}
open Engine
variable {y : Mask}
def bitAt (v : ℕ) (a b : Idx) := v.testBit (pos a.val b.val) = true
structure Tracks (s : Board) (y : Mask) : Prop where
  cap : y.m=s.cap
  fuel : y.n=s.fuel
  symm : ∀ a b, s.load a b = s.load b a
  bound : ∀ a b, a ≠ b → s.load a b ≤ 2
  live : ∀ a b, a ≠ b → (bitAt y.o a b ↔ s.load a b=1)
  full : ∀ a b, bitAt y.d a b ↔ a=b ∨ s.load a b=2

theorem bitEdge : bitAt (edge i.val j.val) a b ↔ a=i ∧ b=j ∨ a=j ∧ b=i := by
  simp only [bitAt,edge,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,pos]
  have eq (x y : Idx) : 11*x.val+y.val = 11*a.val+b.val ↔ a=x ∧ b=y := by
    constructor
    · intro h;have : x.val=a.val := by omega
      exact ⟨Fin.ext this.symm,Fin.ext (by omega)⟩
    · rintro ⟨rfl,rfl⟩;rfl
  simp only [eq]

theorem bitSlots (ne : a ≠ b) :
    bitAt (slots i.val j.val k.val) a b ↔ inTri i j k a ∧ inTri i j k b := by
  have join (p q : ℕ) : bitAt (p ||| q) a b ↔ bitAt p a b ∨ bitAt q a b := by
    simp only [bitAt,Nat.testBit_or,Bool.or_eq_true]
  simp only [slots,join,bitEdge,inTri]
  grind

theorem Tracks.optionsOK (p : Tracks s y) :
    (options y i.val j.val).testBit k.val = true ↔ Allowed s i j k := by
  have h (a : Idx) : y.d.testBit (11*a.val+k.val) = false ↔ a ≠ k ∧ s.load a k < 2 := by
    rw [←Bool.not_eq_true]
    change ¬ bitAt y.d a k ↔ _
    rw [p.full]
    by_cases e : a=k
    · simp [e]
    · have := p.bound _ _ e;simp only [e,false_or,ne_eq,not_false_eq_true,true_and];omega
  have logic (x a b : Bool) : (x ^^ (x && (a || b))) = true ↔
      x=true ∧ a=false ∧ b=false := by decide +revert
  simp only [options,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,
    logic,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,h,p.cap,Allowed]
  have lt : k.val < 11 := k.isLt
  simp only [lt_min_iff,lt,true_and,Nat.lt_succ_iff];tauto

theorem Tracks.push (p : Tracks s y) (ne : i ≠ j) (one : s.load i j = 1)
    (w : Allowed s i j k) :
    Tracks (s.push i j k) (Engine.push y i.val j.val k.val) := by
  have lim (a b : Idx) (d : a ≠ b) (t : inTri i j k a ∧ inTri i j k b) :
      s.load a b < 2 := by
    have u := p.symm i j
    have v := p.symm j k
    have z := p.symm i k
    unfold Allowed at w
    unfold inTri at t
    grind
  have bits (a b : Idx) (d : a ≠ b) :
      (bitAt (Engine.push y i.val j.val k.val).o a b ↔ (s.push i j k).load a b=1) ∧
      (bitAt (Engine.push y i.val j.val k.val).d a b ↔ (s.push i j k).load a b=2) := by
    have l := p.live a b d
    have r := p.full a b
    have q := bitSlots (i:=i) (j:=j) (k:=k) d
    have m := lim a b d
    unfold bitAt at *
    simp only [Engine.push,Board.push,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and,
      Bool.and_eq_true,Bool.or_eq_true,count]
    grind
  refine ⟨by simp [Board.push,Engine.push,p.cap],by simp [Board.push,Engine.push,p.fuel],?_,?_,
    fun a b d => (bits a b d).1,?_⟩
  · intro a b
    simp only [Board.push,p.symm a b,and_comm]
  · intro a b d
    have r := p.bound a b d
    have t := lim a b d
    simp only [Board.push,count];split
    · next e => exact t e
    · exact r
  · intro a b
    by_cases d : a=b
    · subst b
      have u := (p.full a a).mpr (Or.inl rfl)
      simp [bitAt] at u
      simp [bitAt,Engine.push,Nat.testBit_or,u]
    · simpa only [d,false_or] using (bits a b d).2
#print axioms Tracks.push
end
end Square11.Geometry.Scan

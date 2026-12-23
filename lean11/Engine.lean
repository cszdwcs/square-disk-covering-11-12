import Keys
namespace Engine
open SweepKey
def pos (i j : Nat) := 11*i+j
def edge (i j : Nat) := 2^pos i j ||| 2^pos j i
def faces (a b c : Nat) := 2^(256*a+16*b+c) ||| 2^(256*b+16*a+c)
def tri (i j k : Nat) := faces i j k ||| faces j k i ||| faces k i j
def slots (i j k : Nat) := edge i j ||| edge j k ||| edge k i
structure Mask where
  o : Nat
  d : Nat
  f : Nat
  m : Nat
  n : Nat

def push (s : Mask) (i j k : Nat) : Mask :=
  let e := slots i j k
  ⟨s.o ^^^ e,s.d ||| (s.o &&& e),s.f ||| tri i j k,max s.m (k+1),s.n-1⟩
def options (s : Mask) (i j : Nat) :=
  let all := 2^(min 11 (s.m+1))-1
  all ^^^ (all &&& ((s.d >>> (11*i)) ||| (s.d >>> (11*j))))
def pivot (s : Mask) (i j : Nat) :=
  decide (i < j) && decide (j < 11) && s.o.testBit (pos i j)
def pm (p i : Nat) := if i < 11 then p / 11^i % 11 else i
def undo (p r : Nat) := (List.range 11).all fun i => pm r (pm p i) == i
def atFace (f w p j : Nat) :=
  let v := fun z => pm p (label w j z)
  f.testBit (256*v 0+16*v 1+v 2) && decide (v 0 < 15) && decide (v 1 < 15) && decide (v 2 < 15)
def leaf (f w p r : Nat) :=
  undo p r && (List.range 24).all (atFace f w p)
inductive Plan where
 | nil
 | win (z p r : Nat)
 | fork (i j : Nat) (kids : Plan)
 | more (k : Nat) (child rest : Plan)

def check (keyAt : Nat → Nat) : Plan → Mask → Option (Nat × Nat × Nat) → Bool
 | .nil,s,none => (s.o == 0) && (!(s.n == 0) || decide (s.m < 11))
 | .nil,_,some (_,_,v) => v == 0
 | .win z p r,s,none => leaf s.f (keyAt z) p r
 | .fork i j t,s,none => pivot s i j && ((s.n == 0) || check keyAt t s (some (i,j,options s i j)))
 | .more k a b,s,some (i,j,v) => decide (k < 11) && v.testBit k &&
      check keyAt a (push s i j k) none && check keyAt b s (some (i,j,v ^^^ 2^k))
 | _,_,_ => false
end Engine

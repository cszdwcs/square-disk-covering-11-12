import Packet
namespace SweepKey
-- Low 20 bits give the four corner witness indices. Each subsequent 12 bits hold
-- the three ordered labels (0..10 sites, 11..14 sides).
def key (w p : Nat) :=
  if 24 ≤ Packet.u p then (Packet.u p-24)/2 else
  if 25 ≤ Packet.v p then (Packet.v p-25)/2 else
  (w / 2^(5*(Packet.x p/2-1)))%32
def label (w j z : Nat) := w / 2^(20+12*j+4*z) % 16
def has (w j i : Nat) :=
  (label w j 0 == i) || (label w j 1 == i) || (label w j 2 == i)
def accepts (w p : Nat) : Bool :=
  let i := Packet.x p / 2 - 1
  let j := key w p
  decide (i<11) && decide (j<24) &&
  (Packet.x p == 2+2*i) && (Packet.y p == 3+2*i) && has w j i &&
  ((Packet.u p == 24+2*j) || ((Packet.u p == 0) && has w j 11) ||
    ((Packet.u p == 1) && has w j 13)) &&
  ((Packet.v p == 25+2*j) || ((Packet.v p == 0) && has w j 12) ||
    ((Packet.v p == 1) && has w j 14))
def fits : List Nat → List (List Nat × Nat) → Bool
| [],[] => true
| w::ws,(l,_)::ls => l.all (accepts w) && fits ws ls
| _,_ => false
end SweepKey

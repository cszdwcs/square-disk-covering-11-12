namespace Packet
def B : Nat := 4503599627370496
def O : Nat := 549755813888
def x (p : Nat) := p%128
def y (p : Nat) := (p/128)%128
def u (p : Nat) := (p/16384)%128
def v (p : Nat) := (p/2097152)%128
def a (p : Nat) := (p/268435456)%1099511627776
def b (p : Nat) := (p/295147905179352825856)%1099511627776
def h (p : Nat) := p/324518553658426726783156020576256
def valid (p : Nat) := Nat.ble (a p*a p+b p*b p+2*O*O) (h p*h p+2*O*(a p+b p))
def lhs (p : Nat) := a p*B^(x p)+b p*B^(y p)+O*(B^(u p)+B^(v p))
def rhs (p : Nat) := a p*B^(u p)+b p*B^(v p)+O*(B^(x p)+B^(y p))
def sum (f : Nat → Nat) : List Nat → Nat
 | [] => 0
 | p::ps => f p + sum f ps
def check (l : List Nat) (g : Nat) :=
  l.all valid && Nat.ble (4*sum h l+2*g+1) B &&
  Nat.ble (21251650*sum h l+1) (100000000*g) &&
  Nat.beq (sum lhs l + g) (sum rhs l + g*B)
end Packet

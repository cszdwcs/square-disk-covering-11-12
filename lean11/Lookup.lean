import Engine
namespace Engine
inductive Index where
 | leaf (ws : List Nat)
 | fork (a b : Index)
def fetch : Index → Nat → Nat
 | .leaf ws,z => ws[z]?.getD 0
 | .fork a b,z => if z%2=0 then fetch a (z/2) else fetch b (z/2)
end Engine

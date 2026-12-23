import Keys
import Packets.C194
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
namespace SweepKey
def keys194 : List Nat := [333267013623877424336938067214658554949699801883702287307510861813027143074960180332969045219]
theorem batch194 : fits keys194 Packet.records194 = true := by decide +kernel
#print axioms batch194
end SweepKey

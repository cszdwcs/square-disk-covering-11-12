import TriBits
import InitNums
namespace Square11.Geometry.Scan
open Engine
set_option exponentiation.threshold 4096
set_option maxHeartbeats 60000000
set_option maxRecDepth 80000
def row1 : Rows := ([0, 4, 3], [0, 5, 1], [1, 6, 2], [3, 7, 2])
def mask1 : Mask := ⟨1813831559525671278673968,1329552593591375250708933088888813775,128175065884058897087620092266515408876054283653060166805248551278383936621364057881923900818812734631719911543910291951998326774157673066345736288620084879608891792136818731648771653213754002646594636258317949215212588873513457562930716077474531933799258354159403544138989593745306766111999541010357003142501185989597769850001819450500381983350895955701863228037627821869008687164876466711558417154221114563248531041672857085066020411189519894814852849594993442817306883412748942079325752076629307762272126289462522954710672879282032046431255920531307282902532969401652545211139243890529580269866878651951860046532858041466435786444916482476551373639561213721770134111345190351701220196753356591047631132195917444939424439724251919763207082962730718708307725739477520900961570317146341109129128465403278186927380651126152860600405492746941506335828332273579569429433198032677686405574916526121403111150895069998465740054818671187734714992569996330170291920526505303680252704784536178185741264404391223190881734745217344299768615171140012736449582232025710125375591809910617730152295799443662840164692015950751121289974241067932656245292400640,8,12⟩
theorem start1 : initCheck row1 mask1 = true := by decide +kernel
theorem diag1 : (List.range 11).all (fun x => !mask1.f.testBit (256*x+16*x+x)) = true := by decide +kernel
theorem faces1 : Records (startBoard row1 mask1.m) mask1 row1 := by
  intro G h bor _
  unfold row1 at bor
  obtain ⟨l,b,r,t⟩ := bor
  have u0 := triValid h 0 11 12 (by decide) (by decide) (by decide) (l.first 0 rfl).1
  have u1 := triValid h 1 13 12 (by decide) (by decide) (by decide) (r.first 1 rfl).1
  have u2 := triValid h 2 13 14 (by decide) (by decide) (by decide) (r.last 2 rfl).1
  have u3 := triValid h 3 11 14 (by decide) (by decide) (by decide) (l.last 3 rfl).1
  have u4 := triValid h 0 4 11 (by decide) (by decide) (by decide) (nextPair l.pairs).1.1
  have u5 := triValid h 4 3 11 (by decide) (by decide) (by decide) (nextPair (nextPair l.pairs).2).1.1
  have u6 := triValid h 0 5 12 (by decide) (by decide) (by decide) (nextPair b.pairs).1.1
  have u7 := triValid h 5 1 12 (by decide) (by decide) (by decide) (nextPair (nextPair b.pairs).2).1.1
  have u8 := triValid h 1 6 13 (by decide) (by decide) (by decide) (nextPair r.pairs).1.1
  have u9 := triValid h 6 2 13 (by decide) (by decide) (by decide) (nextPair (nextPair r.pairs).2).1.1
  have u10 := triValid h 3 7 14 (by decide) (by decide) (by decide) (nextPair t.pairs).1.1
  have u11 := triValid h 7 2 14 (by decide) (by decide) (by decide) (nextPair (nextPair t.pairs).2).1.1
  exact (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits u0 u1) u2) u3) u4) u5) u6) u7) u8) u9) u10) u11)
#print axioms faces1
#print axioms start1
end Square11.Geometry.Scan

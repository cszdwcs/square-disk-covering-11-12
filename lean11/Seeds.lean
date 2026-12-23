import Filter
namespace Square11.Geometry.Scan
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
def pairs : List Pair :=
  ((List.finRange 11).flatMap (fun a => (List.finRange 11).map fun b => (a,b))).filter Short
def raw : List (Pair × Pair) :=
  pairs.flatMap fun a => (pairs.filter (validPair a)).map fun b => (a,b)
theorem pairmem (p : Pair) (h : Short p = true) : p ∈ pairs := by
  unfold pairs
  rw [List.mem_filter]
  exact ⟨List.mem_flatMap.mpr ⟨p.1, by simp, List.mem_map.mpr ⟨p.2,by simp,rfl⟩⟩,h⟩
theorem tested (a b : Pair) (ha : Short a = true) (hb : Short b = true)
    (e : validPair a b=true) : (a,b) ∈ raw :=
  List.mem_flatMap.mpr ⟨a,pairmem _ ha,List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨pairmem _ hb,e⟩,rfl⟩⟩
theorem paircount : pairs.length=29 := by decide +kernel
theorem rawcount : raw.length=221 := by decide +kernel

def DecodePair (p : Pair × Pair) : Code := ⟨p.1.1,p.2.1,p.1.2,p.2.2⟩
theorem start {g : Diagram} (h : Legal g) :
    ∃ n ≤ 22, ∃ q : SweepRun g n, ∃ f : Frame g, Extracts q f ∧
    ∃ p ∈ raw, ∃ σ, Codes f σ (DecodePair p) := by
  obtain ⟨n,m,⟨q⟩⟩ := timed h
  obtain ⟨f,e⟩ := frame h q
  obtain ⟨σ,c,d⟩ := encode h f
  obtain ⟨l,r,e'⟩ := codeFilter h d
  exact ⟨n,m,q,f,e,_,tested _ _ l r e',σ,d⟩
#print axioms paircount
#print axioms rawcount
#print axioms start
end Square11.Geometry.Scan

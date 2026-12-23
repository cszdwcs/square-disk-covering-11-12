import Initial
namespace Square11.Geometry.Scan
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
abbrev Rows := List Idx × List Idx × List Idx × List Idx
def rename (f : Idx → Idx) (v : Rows) : Rows :=
  (v.1.map f,v.2.1.map f,v.2.2.1.map f,v.2.2.2.map f)
def oriented (d : Fin 8) (s : Rows) : Rows :=
  let l := s.1
  let b := s.2.1
  let r := s.2.2.1
  let t := s.2.2.2
  match d.val with
  | 0 => (l,b,r,t)
  | 1 => (b,l,t,r)
  | 2 => (l.reverse,t,r.reverse,b)
  | 3 => (t,l.reverse,b,r.reverse)
  | 4 => (r,b.reverse,l,t.reverse)
  | 5 => (b.reverse,r,t.reverse,l)
  | 6 => (r.reverse,t.reverse,l.reverse,b.reverse)
  | _ => (t.reverse,r.reverse,b.reverse,l.reverse)
def seedRow (p : Pair × Pair) : Rows := (west p.1,south p.2,east p.1,north p.2)
def frameRow {g} (f : Frame g) : Rows := (f.left,f.base,f.right,f.top)

def lut (p : ℕ) (i : Idx) : Idx := ⟨p / 11^i.val % 11,by omega⟩
def permOK (p r : ℕ) := (List.finRange 11).all fun i => lut r (lut p i) == i
def verifyRow (L : List Rows) (a : Pair × Pair) (z : ℕ × Fin 8 × ℕ × ℕ) : Bool :=
  match L[z.1]? with
  | none => false
  | some row => permOK z.2.2.1 z.2.2.2 &&
        decide (rename (lut z.2.2.1) (oriented z.2.1 row) = seedRow a)
def checkRows (L : List Rows) : List (Pair × Pair) → List (ℕ × Fin 8 × ℕ × ℕ) → Bool
 | [],[] => true
 | a::s,z::zs => verifyRow L a z && checkRows L s zs
 | _,_ => false
theorem checkedRow {L : List Rows} {a z} (ok : verifyRow L a z=true) :
    ∃ r ∈ L, ∃ d, ∃ σ : Idx ≃ Idx, rename σ (oriented d r) = seedRow a := by
  rcases z with ⟨j,d,m,n⟩
  unfold verifyRow at ok
  split at ok
  · contradiction
  · next r e =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      have inv (i) : lut n (lut m i) = i :=
        beq_iff_eq.mp (List.all_eq_true.mp ok.1 i (by simp))
      have inj : Function.Injective (lut m) :=
        fun i k v => (inv i).symm.trans ((congrArg (lut n) v).trans (inv k))
      have bij : Function.Bijective (lut m) :=
        (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩
      exact ⟨r,List.mem_of_getElem? e,d,Equiv.ofBijective _ bij,ok.2⟩
theorem checkedRows {L : List Rows} {a : Pair × Pair} {P : List (Pair × Pair)}
    {Z} (ok : checkRows L P Z=true) (ma : a ∈ P) :
    ∃ r ∈ L, ∃ d, ∃ σ : Idx ≃ Idx, rename σ (oriented d r) = seedRow a := by
  induction P generalizing Z with
  | nil => contradiction
  | cons x xs ih =>
    cases Z with
    | nil => contradiction
    | cons z zs =>
      rw [checkRows,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp ma with rfl|e
      · exact checkedRow ok.1
      · exact ih ok.2 e
theorem byRows (L : List Rows) (Z) (ok : checkRows L seeds Z=true)
    {g : Diagram} (h : Legal g) :
    ∃ n ≤ 22, ∃ q : SweepRun g n, ∃ f : Frame g, Chrono q f ∧
    ∃ r ∈ L, ∃ d : Fin 8, ∃ σ : Idx ≃ Idx,
      frameRow f = rename σ (oriented d r) := by
  obtain ⟨n,hn,q,f,c,p,w,σ,v⟩ := initial h
  obtain ⟨r,m,d,π,e⟩ := checkedRows ok w
  refine ⟨n,hn,q,f,c,r,m,d,π.trans σ,?_⟩
  have aux : frameRow f = rename σ (seedRow p) := by
    unfold frameRow
    rw [v.1,v.2.1,v.2.2.1,v.2.2.2]
    rfl
  rw [aux,←e]
  simp [rename,List.map_map,Function.comp_def]
#print axioms byRows
end Square11.Geometry.Scan

import Horizontal
namespace Square11.Geometry.Scan
open Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {g : Diagram} {i j a b d h k : Idx} {s t : St} {e : Event}

theorem switchLeft (o : Order g) (ap : Applies g s t e) (l : OccL g s a) (r : OccL g t b) (k : Idx) :
    Diff (k=a) (k=b) ↔ hits e (wall 0) (site k) := by
  have x : Edge g s.live (wall 0) (site k) ↔ k=a := ⟨fun u => uniqueL o u l,fun q => q.symm ▸ l⟩
  have y : Edge g t.live (wall 0) (site k) ↔ k=b := ⟨fun u => uniqueL o u r,fun q => q.symm ▸ r⟩
  rw [←x,←y]
  exact ap.change _ _
theorem switchRight (o : Order g) (ap : Applies g s t e) (l : OccR g s a) (r : OccR g t b) (k : Idx) :
    Diff (k=a) (k=b) ↔ hits e (site k) (wall 2) := by
  have x : Edge g s.live (site k) (wall 2) ↔ k=a := ⟨fun u => uniqueR o u l,fun q => q.symm ▸ l⟩
  have y : Edge g t.live (site k) (wall 2) ↔ k=b := ⟨fun u => uniqueR o u r,fun q => q.symm ▸ r⟩
  rw [←x,←y]
  exact ap.change _ _

theorem swapPair (n : i ≠ j) (e : ∀ k : Idx, Diff (k=a) (k=b) ↔ k=i ∨ k=j) :
    PairAt i j a b := by
  have t := (e i).mpr (Or.inl rfl)
  have u := (e j).mpr (Or.inr rfl)
  unfold Diff at t u
  rcases t with ⟨l,_⟩|⟨l,_⟩ <;> rcases u with ⟨r,_⟩|⟨r,_⟩
  · exact False.elim (n (l.trans r.symm))
  · exact Or.inl ⟨l.symm,r.symm⟩
  · exact Or.inr ⟨r.symm,l.symm⟩
  · exact False.elim (n (l.trans r.symm))
theorem constPair (e : ∀ k : Idx, Diff (k=a) (k=b) ↔ False) : a=b := by
  by_contra n
  exact (e a).mp (Or.inl ⟨rfl,n⟩)

theorem payone (o : Order g) (ord : g.lt i j) (h : g.lt a b) (z : PairAt a b d k) :
    onEdge i j d k = count (i=a ∧ j=b) := by
  have f : ¬(i=b ∧ j=a) := by rintro ⟨rfl,rfl⟩;exact o.asym ord h
  unfold onEdge
  congr 1
  apply propext
  rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold PairAt <;> grind

def fee (i j : Idx) (e : Event) : ℕ := if middle e then count (hits e (site i) (site j)) else 0

theorem splitFee (o : Order g) (ord : g.lt i j) (ap : Applies g s t e)
    (la : OccL g s a) (lb : OccL g t b) (ra : OccR g s d) (rb : OccR g t h) :
    count (hits e (site i) (site j)) = onEdge i j a b + onEdge i j d h + fee i j e := by
  have l := switchLeft o ap la lb
  have r := switchRight o ap ra rb
  obtain ⟨x,k,y⟩ := e
  cases x with
  | inl p =>
    have eq := constPair (a:=a) (b:=b) (by simpa [hits,Changed,wall,site] using l)
    subst b
    cases y with
    | inl q =>
      have er := constPair (a:=d) (b:=h) (by simpa [hits,Changed,wall,site] using r)
      subst h
      simp [fee,middle,site,vanish (o.ne ord)]
    | inr w =>
      have t : w=2 := ap.order.2
      subst w
      have gt : g.lt p k := ap.order.1
      have p0 : PairAt p k d h := swapPair (o.ne gt) (by simpa [hits,Changed,wall,site] using r)
      rw [vanish (o.ne ord),zero_add,payone o ord gt p0]
      simp [fee,middle,hits,Changed,site,eq_comm]
  | inr p =>
    have q : p=0 := ap.order.1
    subst p
    cases y with
    | inl v =>
      have er := constPair (a:=d) (b:=h) (by simpa [hits,Changed,wall,site] using r)
      subst h
      have gt : g.lt k v := ap.order.2
      have p0 : PairAt k v a b := swapPair (o.ne gt) (by simpa [hits,Changed,wall,site,or_comm] using l)
      rw [vanish (o.ne ord),add_zero,payone o ord gt p0]
      simp [fee,middle,hits,Changed,site,eq_comm]
    | inr w =>
      have z := ap.one
      simp [site] at z
#print axioms splitFee
end
end Square11.Geometry.Scan

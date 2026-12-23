import Prune
namespace Square11.Geometry.Scan
set_option maxHeartbeats 1200000
variable {g : Diagram} {i j k : Idx} {s t u : St} {a z : Vtx}

abbrev Memory := Vtx → Vtx → Prop
def Honest (g : Diagram) (s : St) (M : Memory) : Prop :=
  ∀ a z, M a z → ∃ p : St, p.atMost s ∧ Bar g p.b p.d ∧ Edge g p.live a z
def push (g : Diagram) (s t : St) (M : Memory) : Memory :=
  Forget t (fun a z => M a z ∨ Edge g s.live a z)

theorem pushOK {M : Memory} (old : Honest g s M) (now : Bar g s.b s.d)
    (st : s.atMost t) : Honest g t (push g s t M) := by
  rintro a z ⟨h|h,_,_⟩
  · obtain ⟨p,a1,a2,a3⟩ := old a z h
    exact ⟨p,trans a1 st,a2,a3⟩
  · exact ⟨s,st,now,h⟩

def NoRebuild (g : Diagram) (s t : St) (M : Memory) :=
  ∀ a z, Edge g t.live a z → ¬Edge g s.live a z → ¬M a z

theorem safe {M : Memory} (old : Honest g s M) (bar : Bar g t.b t.d)
    (st : s.atMost t) : NoRebuild g s t M := by
  intro a z e ne h
  obtain ⟨p,ps,bp,hp⟩ := old _ _ h
  exact ne (edgeInterval bp bar ps st hp e)

theorem bars {n : ℕ} {b d : State} (h : History g b d n) : Bar g b d := by
  cases h <;> assumption

def BanFree (g : Diagram) (s : St) : Prop :=
  ∀ i j, Edge g s.live (site i) (site j) →
    ¬ ((g.link (site i) (wall 0) ∧ g.link (site j) (wall 2)) ∨
       (g.link (site i) (wall 1) ∧ g.link (site j) (wall 3)) ∨
       (g.link (site j) (wall 0) ∧ g.link (site i) (wall 2)) ∨
       (g.link (site j) (wall 1) ∧ g.link (site i) (wall 3)))

theorem noBan (h : Legal g) (a : Bar g s.b s.d) : BanFree g s := by
  intro i j e
  have m := (a.2 _ _ e).1
  have f := h.2.1 i j (Or.inr m)
  have r := h.2.1 j i (Or.inr (sym h m))
  rintro (k|k|k)
  · exact f (Or.inl k)
  · exact f (Or.inr k)
  · exact r k

-- Relative order test in L tail ++ top ++ reverse R tail.
def OccL (g : Diagram) (s : St) (i : Idx) := Edge g s.live (wall 0) (site i)
def OccR (g : Diagram) (s : St) (i : Idx) := Edge g s.live (site i) (wall 2)

theorem left_veto (st : s.atMost t) (tu : t.atMost u)
    (l : g.lt i j) (m : i ∈ s.live) (n : i ∈ u.live) (p : OccL g t j) : False :=
  p.2.2 _ (liveInterval st tu m n) l

theorem right_veto (st : s.atMost t) (tu : t.atMost u)
    (l : g.lt i j) (m : j ∈ s.live) (n : j ∈ u.live) (p : OccR g t i) : False :=
  p.2.2 _ (liveInterval st tu m n) l

theorem noExit {b d : State} (tgt : St) (next : St.atMost ⟨b,insert i d⟩ tgt)
    (future : i ∈ tgt.live) : False :=
  (Finset.mem_sdiff.mp future).2 (next.2 (Finset.mem_insert_self i d))

-- Shadows the forward scan and retains only old adjacencies whose endpoints are live.
inductive Guarded (g : Diagram) : St → Memory → Nat → Prop where
| finish {s : St} {M} : BanFree g s → s.b=Finset.univ → Border g s.live 3 →
    Guarded g s M 0
| enter {s : St} {M i n} : BanFree g s → i ∉ s.b → i ∉ s.d →
    NoRebuild g s ⟨insert i s.b,s.d⟩ M →
    FlipFace g (insert i s.b \ s.d) i →
    Guarded g ⟨insert i s.b,s.d⟩ (push g s ⟨insert i s.b,s.d⟩ M) n →
    Guarded g s M (n+1)
| leave {s : St} {M i n} : BanFree g s → i ∈ s.b → i ∉ s.d →
    NoRebuild g s ⟨s.b,insert i s.d⟩ M →
    FlipFace g s.live i →
    Guarded g ⟨s.b,insert i s.d⟩ (push g s ⟨s.b,insert i s.d⟩ M) n →
    Guarded g s M (n+1)

theorem keep {b d : State} {n} (h : Legal g) (hist : History g b d n)
    (M : Memory) (old : Honest g ⟨b,d⟩ M) : Guarded g ⟨b,d⟩ M n := by
  induction hist generalizing M with
  | endStep now done border => exact .finish (noBan h now) done border
  | @enter b d i k now fresh live face rest ih =>
    have st : St.atMost ⟨b,d⟩ ⟨insert i b,d⟩ :=
      ⟨Finset.subset_insert _ _,Finset.Subset.refl _⟩
    exact .enter (noBan h now) fresh live (safe old (bars rest) st) face
      (ih _ (pushOK old now st))
  | @exitStep b d i k now alive live face rest ih =>
    have st : St.atMost ⟨b,d⟩ ⟨b,insert i d⟩ :=
      ⟨Finset.Subset.refl _,Finset.subset_insert _ _⟩
    exact .leave (noBan h now) alive live (safe old (bars rest) st) face
      (ih _ (pushOK old now st))
theorem guarded (h : Legal g) :
    ∃ b, Border g b 1 ∧ ∃ n ≤ 22, Guarded g ⟨b,∅⟩ (fun _ _ => False) n := by
  obtain ⟨b,bot,n,hn,t⟩ := h.1
  exact ⟨b,bot,n,hn,keep h t _ (fun _ _ f => False.elim f)⟩
#print axioms guarded
#print axioms noExit
#print axioms left_veto
#print axioms right_veto
end Square11.Geometry.Scan

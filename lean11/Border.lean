import Start
import Action
namespace Square11.Geometry.Scan
noncomputable section
open Classical
set_option maxHeartbeats 1800000
variable {g : Diagram} {n : ℕ} {E : Fin n → Event} {f : Frame g}
variable {a b c i j k : Idx}
variable {T : Finset (Fin n)} {π : Idx ≃ Idx} {s : Board}
variable {u v w : Wall} {l : List Idx}

def cornerF (G : FaceTable) (a : Idx) (w u : Wall) :=
  G (site a) (wall w) (wall u) ∧ G (site a) (wall u) (wall w)

structure Strip (G : FaceTable) (w u v : Wall) (l : List Idx) : Prop where
  first : ∀ i, l.head? = some i → cornerF G i w u
  last : ∀ i, l.getLast? = some i → cornerF G i w v
  pairs : List.Chain' (fun i j => G (site i) (site j) (wall w) ∧
      G (site j) (site i) (wall w)) l

def Border (G : FaceTable) (r : Rows) :=
  Strip G 0 1 3 r.1 ∧ Strip G 1 0 2 r.2.1 ∧
  Strip G 2 1 3 r.2.2.1 ∧ Strip G 3 0 2 r.2.2.2

theorem stripChain (h : Legal g) (ch : Chain g w a b l)
    (ca : cornerF g.face a w u) (cb : cornerF g.face b w v) :
    Strip g.face w u v l := by
  have core : l.head?=some a ∧ l.getLast?=some b ∧
      List.Chain' (fun i j => Face g w i j ∧ Face g w j i) l := by
    clear ca cb
    induction ch with
    | one => simp
    | @cons a m b l _ f ch ih =>
      obtain ⟨t,rfl⟩ := firstEl ch
      exact ⟨rfl,ih.2.1,List.chain'_cons.mpr ⟨⟨f,swapFace h f⟩,ih.2.2⟩⟩
  exact ⟨fun i e => (Option.some.inj (core.1.symm.trans e)) ▸ ca,
         fun i e => (Option.some.inj (core.2.1.symm.trans e)) ▸ cb,core.2.2⟩

theorem borderFrame (h : Legal g) (f : Frame g) : Border g.face (frameRow f) := by
  have ca := swap h f.ca
  have da := swap h f.cd
  have flip {a b c} (e : g.face a b c) := turn h (swap h e)
  exact ⟨stripChain h f.l ⟨ca,flip ca⟩ ⟨da,flip da⟩,
    stripChain h f.d ⟨flip ca,ca⟩ ⟨flip f.cb,f.cb⟩,
    stripChain h f.r ⟨f.cb,flip f.cb⟩ ⟨f.cc,flip f.cc⟩,
    stripChain h f.t ⟨flip da,da⟩ ⟨flip f.cc,f.cc⟩⟩

variable {G : FaceTable}
theorem Strip.back (e : Strip G w u v l.reverse) : Strip G w v u l := by
  refine ⟨fun i z => e.last i (by simpa using z),fun i z => e.first i (by simpa using z),?_⟩
  exact List.Chain'.imp (fun _ _ m => And.symm m) (List.chain'_reverse.mp e.pairs)

theorem Strip.pull {τ : Wall → Wall} (e : Strip G (τ w) (τ u) (τ v) (l.map π)) :
    Strip (Relabel G π τ) w u v l := by
  exact ⟨fun i z => e.first (π i) (by simp [z]),fun i z => e.last (π i) (by simp [z]),
    (List.chain'_map _).mp e.pairs⟩
#print axioms borderFrame
end
end Square11.Geometry.Scan

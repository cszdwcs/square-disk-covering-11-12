import Frame
namespace Square11.Geometry.Scan
set_option maxHeartbeats 1600000
abbrev Hits (g : Diagram) (i : Idx) (w : Fin 4) := g.link (site i) (wall w)
variable {g : Diagram} {a b i j : Idx} {w t r : Fin 4} {l : List Idx}

theorem chainTouch (h : Legal g) (C : Chain g w a b l)
    (hb : Hits g b w) {x} (m : x ∈ l) : Hits g x w := by
  induction C with
  | one k =>
    rw [List.mem_singleton] at m; rwa [m]
  | cons _ e _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact (links h e).2.2
    · exact ih hb m

theorem betweenSides (C : Chain g w a b l) (h : Legal g)
    (sep : ∀ i j, (i=j ∨ g.link (site i) (site j)) → Hits g i t → ¬Hits g j r)
    (ha : Hits g a t) (hb : Hits g b r) :
    ∃ i ∈ l, ¬Hits g i t ∧ ¬ Hits g i r := by
  induction C with
  | one a => exact (sep a a (Or.inl rfl) ha hb).elim
  | @cons i j k l ne e c ih =>
    by_cases p : Hits g j t
    · obtain ⟨x,m,q,s⟩ := ih p hb
      exact ⟨x,List.mem_cons_of_mem _ m,q,s⟩
    · exact ⟨j,List.mem_cons_of_mem _ (chain_mem c).1,p,sep i j (Or.inr (links h e).1) ha⟩

def Sides (g : Diagram) (i : Idx) (L : List (Fin 4)) :=
  ∀ w, Hits g i w ↔ w ∈ L

theorem sepH (h : Legal g) (i j : Idx) (p : i=j ∨ g.link (site i) (site j)) (a : Hits g i 0) :
    ¬Hits g j 2 := fun b => h.2.1 _ _ p (Or.inl ⟨a,b⟩)
theorem sepV (h : Legal g) (i j : Idx) (p : i=j ∨ g.link (site i) (site j)) (a : Hits g i 1) :
    ¬Hits g j 3 := fun b => h.2.1 _ _ p (Or.inr ⟨a,b⟩)
theorem oppH (h : Legal g) (i : Idx) (a : Hits g i 0) : ¬Hits g i 2 :=
  sepH h i i (Or.inl rfl) a
theorem oppV (h : Legal g) (i : Idx) (a : Hits g i 1) : ¬Hits g i 3 :=
  sepV h i i (Or.inl rfl) a

structure Anchors (f : Frame g) where
  l : Idx
  b : Idx
  r : Idx
  t : Idx
  k : Idx
  lm : l ∈ f.left
  bm : b ∈ f.base
  rm : r ∈ f.right
  tm : t ∈ f.top
  A : Sides g f.A [0,1]
  B : Sides g f.B [1,2]
  C : Sides g f.C [2,3]
  D : Sides g f.D [0,3]
  L : Sides g l [0]
  Btm : Sides g b [1]
  R : Sides g r [2]
  T : Sides g t [3]
  K : Sides g k []

theorem masks {l : List (Fin 4)} {i : Idx}
    (x : Hits g i 0 ↔ 0 ∈ l) (y : Hits g i 1 ↔ 1 ∈ l)
    (z : Hits g i 2 ↔ 2 ∈ l) (u : Hits g i 3 ↔ 3 ∈ l) :
    Sides g i l := by
  intro j
  fin_cases j
  · exact x
  · exact y
  · exact z
  · exact u

theorem anchors (h : Legal g) (f : Frame g) : Nonempty (Anchors f) := by
  have al : Hits g f.A 0 := sym h (links h f.ca).1
  have ab : Hits g f.A 1 := (links h f.ca).2.1
  have bb : Hits g f.B 1 := (links h f.cb).2.2
  have br : Hits g f.B 2 := (links h f.cb).1
  have cr : Hits g f.C 2 := (links h f.cc).1
  have ct : Hits g f.C 3 := (links h f.cc).2.2
  have dl : Hits g f.D 0 := sym h (links h f.cd).1
  have dt : Hits g f.D 3 := (links h f.cd).2.1
  obtain ⟨l,lm,l1,l3⟩ := betweenSides f.l h (sepV h) ab dt
  obtain ⟨b,bm,b0,b2⟩ := betweenSides f.d h (sepH h) al br
  obtain ⟨r,rm,r1,r3⟩ := betweenSides f.r h (sepV h) bb ct
  obtain ⟨t,tm,t0,t2⟩ := betweenSides f.t h (sepH h) dl cr
  obtain ⟨k,k0⟩ := h.2.2.2.2.2.2.2.2
  have l0 := chainTouch h f.l dl lm
  have b1 := chainTouch h f.d bb bm
  have r2 := chainTouch h f.r cr rm
  have t3 := chainTouch h f.t ct tm
  have hr (i) (e : Hits g i 2) : ¬Hits g i 0 := fun a => oppH h i a e
  have ht (i) (e : Hits g i 3) : ¬Hits g i 1 := fun a => oppV h i a e
  refine ⟨⟨l,b,r,t,k,lm,bm,rm,tm,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · apply masks <;> simp [al,ab,oppH h _ al,oppV h _ ab]
  · apply masks <;> simp [bb,br,hr _ br,oppV h _ bb]
  · apply masks <;> simp [cr,ct,hr _ cr,ht _ ct]
  · apply masks <;> simp [dl,dt,oppH h _ dl,ht _ dt]
  · apply masks <;> simp [l0,l1,l3,oppH h _ l0]
  · apply masks <;> simp [b0,b1,b2,oppV h _ b1]
  · apply masks <;> simp [r1,r2,r3,hr _ r2]
  · apply masks <;> simp [t0,t2,t3,ht _ t3]
  · intro w;exact iff_of_false (k0 w) (by simp)
#print axioms anchors
end Square11.Geometry.Scan

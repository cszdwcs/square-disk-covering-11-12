import Delta
namespace Square11.Geometry.Scan
set_option maxHeartbeats 1600000
variable {g : Diagram} {n : ℕ} {s t : St} {p q : Vtx} {a b : Idx}

structure Event where
  x : Vtx
  i : Idx
  y : Vtx

structure Applies (g : Diagram) (s t : St) (e : Event) : Prop where
  order : Between g e.x e.y e.i
  face : g.face e.x (site e.i) e.y
  change : ∀ u v, Diff (Edge g s.live u v) (Edge g t.live u v) ↔ Changed e.x e.i e.y u v
  drop : ∃ u v, Edge g s.live u v ∧ ¬Edge g t.live u v
  one : (∃ j, e.x = site j) ∨ (∃ j, e.y = site j)
  mid : e.i ∈ s.live ∨ e.i ∈ t.live

theorem event (o : Order g) (x : s.live.Nonempty) (y : t.live.Nonempty)
    (m : Move g s t) : ∃ e, Applies g s t e := by
  cases m with
  | @enter b d i m z f =>
    have eq : insert i b \ d = insert i (b \ d) := by
      ext j; by_cases h : j=i
      · subst j;simp [z]
      · simp [h]
    have n : i ∉ b \ d := by simp [m]
    rw [eq] at f
    have hi := Finset.mem_insert_self i (b \ d)
    obtain ⟨l,a⟩ := pred o hi
    obtain ⟨r,c⟩ := succ o hi
    have e := merged o x n a c
    refine ⟨⟨l,i,r⟩,strictlyBetween a c,f _ _ a c,?_,?_,?_,Or.inr ?_⟩
    · simp only [St.live,eq];exact fun _ _ => delta o x n a c
    · refine ⟨l,r,e,?_⟩
      simp only [St.live,eq];exact fun w => clear w (strictlyBetween a c) hi
    · cases l <;> cases r
      · exact Or.inl ⟨_,rfl⟩
      · exact Or.inl ⟨_,rfl⟩
      · exact Or.inr ⟨_,rfl⟩
      · exact False.elim e
    · simp only [St.live,eq]; exact hi
  | @leave b d i m z f =>
    have eq : b \ d = insert i (b \ insert i d) := by
      ext j; by_cases h : j=i
      · subst j; simp [m,z]
      · simp [h]
    have n : i ∉ b \ insert i d := by simp
    rw [eq] at f
    have hi := Finset.mem_insert_self i (b \ insert i d)
    obtain ⟨l,a⟩ := pred o hi
    obtain ⟨r,c⟩ := succ o hi
    have e := merged o y n a c
    refine ⟨⟨l,i,r⟩,strictlyBetween a c,f _ _ a c,?_,?_,?_,Or.inl ?_⟩
    · intro u v
      simp only [St.live,eq]
      rw [←delta (c:=u) (d:=v) o y n a c];exact or_comm
    · refine ⟨l,site i,?_,fun w => n (rightEnd w)⟩
      simp only [St.live,eq]; exact a
    · cases l <;> cases r
      · exact Or.inl ⟨_,rfl⟩
      · exact Or.inl ⟨_,rfl⟩
      · exact Or.inr ⟨_,rfl⟩
      · exact False.elim e
    · simp only [St.live,eq];exact hi

def middle (e : Event) := (∃ i, e.x=site i) ∧ (∃ i, e.y=site i)
def hits (e : Event) (x y : Vtx) := Changed e.x e.i e.y x y

theorem stepsExist (h : Legal g) (r : Run g n) :
    ∃ events : Fin n → Event, ∀ i : Fin n, Applies g (r.st i.val) (r.st (i.val+1)) (events i) :=
  Classical.axiomOfChoice (fun i : Fin n => event (order h) (r.bar i.val).1
    (r.bar (i.val+1)).1 (r.step i.val i.isLt))

theorem uncancellable (r : Run g n) (e : Fin n → Event)
    (app : ∀ i : Fin n, Applies g (r.st i.val) (r.st (i.val+1)) (e i))
    (A : Finset (Fin n)) (ne : A.Nonempty) (inside : ∀ i ∈ A, middle (e i)) :
    ∃ a b : Idx, ∃ i ∈ A, hits (e i) (site a) (site b) ∧
      ∀ j ∈ A, hits (e j) (site a) (site b) → j=i := by
  obtain ⟨i,m,l⟩ := Finset.exists_min_image A Fin.val ne
  obtain ⟨x,y,old,off⟩ := (app i).drop
  have hit : hits (e i) x y := ((app i).change x y).mp (Or.inl ⟨old,off⟩)
  obtain ⟨⟨a,ax⟩,⟨b,by'⟩⟩ := inside i m
  have verts : ∃ u v, x=site u ∧ y=site v := by
    unfold hits Changed at hit
    rw [ax,by'] at hit
    rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨_,_,rfl,rfl⟩
  obtain ⟨u,v,rfl,rfl⟩ := verts
  refine ⟨u,v,i,m,hit,?_⟩
  intro j mj hj
  rcases (l j mj).eq_or_lt with z|z
  · exact Fin.ext z.symm
  rcases ((app j).change _ _).mpr hj with ⟨w,_⟩|⟨w,_⟩
  · exact (off (r.edge (Nat.le_succ _) z old w)).elim
  · exact (off (r.edge (Nat.le_succ _) (Nat.le_succ_of_le z) old w)).elim
#print axioms stepsExist
#print axioms uncancellable
end Square11.Geometry.Scan

import Action
namespace Square11.Geometry
set_option maxHeartbeats 1400000
abbrev Key := Fin 24
abbrev Triangle := Vtx × Vtx × Vtx
def Inc (t : Triangle) (v : Vtx) : Prop := t.1 = v ∨ t.2.1 = v ∨ t.2.2 = v
def Such (G : FaceTable) (t : Triangle) := G t.1 t.2.1 t.2.2
def RowFits (G : FaceTable) (l : List Nat) : Prop :=
  ∃ T : Key → Triangle, (∀ j, Such G (T j)) ∧
    ∀ p ∈ l, ∃ (i : Idx) (j : Key),
      Packet.x p = 2+2*i.val ∧ Packet.y p = 3+2*i.val ∧ Inc (T j) (site i) ∧
      (Packet.u p = 24+2*j.val ∨ (Packet.u p = 0 ∧ Inc (T j) (wall 0)) ∨
          (Packet.u p = 1 ∧ Inc (T j) (wall 2))) ∧
      (Packet.v p = 25+2*j.val ∨ (Packet.v p = 0 ∧ Inc (T j) (wall 1)) ∨
          (Packet.v p = 1 ∧ Inc (T j) (wall 3)))

noncomputable def slot (c : Config) (q : Key → Pt) (a : Nat) : ℝ :=
  if a = 0 then 0 else if a = 1 then 1 else if a<24 then
    (if a%2=0 then Prod.fst else Prod.snd) (c ⟨((a-2)/2)%11,by omega⟩)
  else
    (if a%2=0 then Prod.fst else Prod.snd) (q ⟨((a-24)/2)%24,by omega⟩)
theorem slots (c : Config) (q : Key → Pt) (i : Idx) :
    slot c q (2+2*i.val)=(c i).1 ∧ slot c q (3+2*i.val)=(c i).2 := by
  have hi : i.val < 11 := i.isLt
  unfold slot
  rw [if_neg (by omega),if_neg (by omega),if_pos (by omega),if_pos (by omega),
      if_neg (by omega),if_neg (by omega),if_pos (by omega),if_neg (by omega)]
  have e : (⟨((2+2*i.val-2)/2)%11,by omega⟩ : Idx) = i := Fin.ext (by dsimp;omega)
  have f : (⟨((3+2*i.val-2)/2)%11,by omega⟩ : Idx) = i := Fin.ext (by dsimp;omega)
  rw [e,f]; exact ⟨rfl,rfl⟩
theorem values (c : Config) (q : Key → Pt) (j : Key) :
    slot c q (24+2*j.val)=(q j).1 ∧ slot c q (25+2*j.val)=(q j).2 := by
  have hi : j.val < 24 := j.isLt
  unfold slot
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  have e : (⟨((24+2*j.val-24)/2)%24,by omega⟩ : Key) = j := Fin.ext (by dsimp;omega)
  have f : (⟨((25+2*j.val-24)/2)%24,by omega⟩ : Key) = j := Fin.ext (by dsimp;omega)
  rw [e,f]; exact ⟨rfl,rfl⟩

theorem meetPacket {c : Config} {s : ℝ} {G : FaceTable} {l : List Nat}
    (h : Has G c s) (m : RowFits G l) : SitesFit c s l := by
  obtain ⟨T,f,legs⟩ := m
  choose q _ a b d using fun j => h _ _ _ (f j)
  have joint (j : Key) (u : Vtx) (w : Inc (T j) u) : Satisfies c s (q j) u := by
    rcases w with rfl|rfl|rfl
    · exact a j
    · exact b j
    · exact d j
  have z : slot c q 0 = 0 := by simp [slot]
  have one : slot c q 1 = 1 := by simp [slot]
  refine ⟨slot c q,z,one,slots c q,?_⟩
  intro p hp
  obtain ⟨i,j,ex,ey,g,u,v⟩ := legs p hp
  have U : slot c q (Packet.u p) = (q j).1 := by
    rcases u with a|⟨a,t⟩|⟨a,t⟩
    · rw [a]; exact (values c q j).1
    · rw [a,z]; exact (show (q j).1=0 from joint j _ t).symm
    · rw [a,one]; exact (show (q j).1=1 from joint j _ t).symm
  have V : slot c q (Packet.v p) = (q j).2 := by
    rcases v with a|⟨a,t⟩|⟨a,t⟩
    · rw [a]; exact (values c q j).2
    · rw [a,z]; exact (show (q j).2=0 from joint j _ t).symm
    · rw [a,one]; exact (show (q j).2=1 from joint j _ t).symm
  rw [U,V,ex,ey,(slots c q i).1,(slots c q i).2]
  have w : D (q j) (c i) ≤ s^2 := joint j _ g
  unfold D at w
  linarith only [w]
def MatchBook (G : FaceTable) : Book → Prop
  | .leaf l => ∃ row ∈ l, RowFits G row.1
  | .pair a b => MatchBook G a ∨ MatchBook G b
theorem linked {c : Config} {s : ℝ} {G : FaceTable} (h : Has G c s) (t : Book)
    (m : MatchBook G t) : t.Named c s := by
  induction t with
  | leaf l =>
    rw [MatchBook] at m
    obtain ⟨a,w,f⟩ := m
    rw [Book.Named]
    exact ⟨a,w,meetPacket h f⟩
  | pair a b i j =>
    rw [MatchBook] at m
    rw [Book.Named]
    exact Or.imp i j m
#print axioms linked
end Square11.Geometry

import Keys
import Decode
namespace Square11.Geometry
open SweepKey
def node (u : Nat) : Vtx := if h : u < 11 then site ⟨u,h⟩ else wall ⟨(u-11)%4,by omega⟩
def triKey (w : Nat) (j : Key) : Triangle :=
 (node (label w j.val 0), node (label w j.val 1), node (label w j.val 2))
def HasKey (G : FaceTable) (w : Nat) := ∀ j, Such G (triKey w j)
theorem memKey {w i : Nat} (j : Key) (h : has w j.val i = true) :
    Inc (triKey w j) (node i) := by
  simp only [has,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with (h|h)|h
  · exact Or.inl (congrArg node h)
  · exact Or.inr (Or.inl (congrArg node h))
  · exact Or.inr (Or.inr (congrArg node h))
theorem fromKey {G : FaceTable} {w : Nat} {l : List Nat}
    (f : HasKey G w) (ok : l.all (accepts w) = true) : RowFits G l := by
  refine ⟨triKey w,f,?_⟩
  intro p hp
  have v := List.all_eq_true.mp ok p hp
  simp only [accepts,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at v
  obtain ⟨⟨⟨⟨⟨⟨hi,hj⟩,e1⟩,e2⟩,e3⟩,e4⟩,e5⟩ := v
  let j : Key := ⟨key w p,hj⟩
  refine ⟨⟨_,hi⟩,j,e1,e2,?_,?_,?_⟩
  · have a := memKey (w:=w) j e3
    rw [node,dif_pos hi] at a
    exact a
  · rcases e4 with (a|⟨b,t⟩)|⟨d,t⟩
    · exact Or.inl a
    · exact Or.inr (Or.inl ⟨b,memKey (w:=w) j t⟩)
    · exact Or.inr (Or.inr ⟨d,memKey (w:=w) j t⟩)
  · rcases e5 with (a|⟨b,t⟩)|⟨d,t⟩
    · exact Or.inl a
    · exact Or.inr (Or.inl ⟨b,memKey (w:=w) j t⟩)
    · exact Or.inr (Or.inr ⟨d,memKey (w:=w) j t⟩)

theorem keyList {G : FaceTable} (ws : List Nat) (l : Packet.Records)
    (h : fits ws l = true) (m : ∃ w ∈ ws, HasKey G w) :
    ∃ x ∈ l, RowFits G x.1 := by
  induction ws generalizing l with
  | nil => simp at m
  | cons w ws ih =>
    cases l with
    | nil => cases h
    | cons r l =>
      rcases r with ⟨a,b⟩
      rw [fits,Bool.and_eq_true] at h
      obtain ⟨k,z,e⟩ := m
      rcases List.mem_cons.mp z with rfl|z
      · exact ⟨_,List.mem_cons_self,fromKey e h.1⟩
      obtain ⟨x,mx,v⟩ := ih l h.2 ⟨k,z,e⟩
      exact ⟨x,List.mem_cons_of_mem _ mx,v⟩
inductive Table where
 | leaf : List Nat → Table
 | fork : Table → Table → Table

def Table.sound : Table → Book → Prop
 | .leaf k, .leaf l => fits k l = true
 | .fork a b, .pair c d => a.sound c ∧ b.sound d
 | _,_ => False

def Table.found (G : FaceTable) : Table → Prop
 | .leaf k => ∃ w ∈ k, HasKey G w
 | .fork a b => a.found G ∨ b.found G

theorem Table.correct {G : FaceTable} (k : Table) (b : Book) (ok : k.sound b)
    (m : k.found G) : MatchBook G b := by
  induction k generalizing b with
  | leaf l =>
    cases b with
    | leaf b => exact keyList l b ok m
    | pair _ _ => exact False.elim ok
  | fork a d i j =>
    cases b with
    | leaf _ => exact False.elim ok
    | pair s t =>
      rw [Table.sound] at ok
      rw [Table.found] at m
      rw [MatchBook]
      exact Or.imp (i s ok.1) (j t ok.2) m
#print axioms Table.correct
end Square11.Geometry

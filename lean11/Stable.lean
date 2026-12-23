import Transfer
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
namespace Square11.Geometry
set_option maxHeartbeats 1600000

instance : Finite Diagram :=
  Finite.of_injective
    (fun g : Diagram => (g.lt,g.link,g.face,g.below))
    (by rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩;simp)
instance : Finite {g : Diagram // Legal g} := inferInstance

-- The least squared radius at which any particular triple can be witnessed.
def permitted : Vtx → Pt → Prop
  | .inl _,_ => True
  | .inr i,p => OnSide i p
def value (c : Config) : Vtx → Pt → ℝ
  | .inl i,p => D p (c i)
  | .inr _,_ => 0

def domain (x y z : Vtx) := {p : Pt | Q p ∧ permitted x p ∧ permitted y p ∧ permitted z p}
def score (c : Config) (x y z : Vtx) (p : Pt) :=
  max (value c x p) (max (value c y p) (value c z p))
def Feasible (c : Config) (R : ℝ) (x y z : Vtx) :=
  ∃ p ∈ domain x y z, score c x y z p ≤ R

theorem closedSide (v : Vtx) : IsClosed {p : Pt | permitted v p} := by
  cases v with
  | inl i => exact isClosed_univ
  | inr j =>
    fin_cases j <;> first | exact isClosed_eq continuous_fst continuous_const | exact isClosed_eq continuous_snd continuous_const

theorem closedTriple (x y z : Vtx) : IsCompact (domain x y z) := by
  have t : IsCompact {p : Pt | Q p} := by
    rw [show {p : Pt | Q p} = (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) by
      ext p; simp only [Set.mem_setOf_eq,Q,Set.mem_prod,Set.mem_Icc,and_assoc]]
    exact (isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  exact t.inter_right ((closedSide x).inter ((closedSide y).inter (closedSide z)))

theorem continuousScore (c : Config) (x y z : Vtx) : Continuous (score c x y z) := by
  have f (i : Vtx) : Continuous (value c i) := by
    cases i with
    | inl i => exact CD _
    | inr _ => exact continuous_const
  exact (f x).max ((f y).max (f z))

theorem stableTriple (c : Config) (R : ℝ) (x y z : Vtx) :
    ∃ e : ℝ, 0 < e ∧ (Feasible c (R+e) x y z → Feasible c R x y z) := by
  classical
  by_cases h : (domain x y z).Nonempty
  · obtain ⟨p,hp,m⟩ := (closedTriple x y z).exists_isMinOn h (continuousScore c x y z).continuousOn
    rcases le_or_gt (score c x y z p) R with t|t
    · exact ⟨1,by norm_num,fun _ => ⟨p,hp,t⟩⟩
    · refine ⟨(score c x y z p-R)/2,by linarith,?_⟩
      rintro ⟨q,hq,hv⟩
      have eq : score c x y z p ≤ score c x y z q := m hq
      exfalso;linarith
  · exact ⟨1,by norm_num,fun ⟨p,hp,_⟩ => (h ⟨p,hp⟩).elim⟩

theorem stableAll (c : Config) (R : ℝ) :
    ∃ e : ℝ, 0 < e ∧ ∀ x y z, Feasible c (R+e) x y z → Feasible c R x y z := by
  classical
  choose eps pos yes using fun t : Triangle => stableTriple c R t.1 t.2.1 t.2.2
  obtain ⟨i,_,m⟩ := Finset.exists_min_image Finset.univ eps (by
    exact ⟨(site 0,site 0,site 0), Finset.mem_univ _⟩)
  refine ⟨eps i,pos i,?_⟩
  rintro x y z ⟨p,hp,t⟩
  exact yes (x,y,z) ⟨p,hp,t.trans (add_le_add le_rfl (m (x,y,z) (Finset.mem_univ _)))⟩

theorem useTriple {c : Config} {r : ℝ} {x y z : Vtx} (h : Feasible c (r^2) x y z) :
    ∃ p, Q p ∧ Satisfies c r p x ∧ Satisfies c r p y ∧ Satisfies c r p z := by
  obtain ⟨p,⟨a,b,d,e⟩,k⟩ := h
  simp only [score,max_le_iff] at k
  have sat (v) (u : permitted v p) (l : value c v p ≤ r^2) : Satisfies c r p v := by
    cases v with
    | inl _ => exact l
    | inr _ => exact u
  exact ⟨p,a,sat x b k.1,sat y d k.2.1,sat z e k.2.2⟩
#print axioms stableAll
end Square11.Geometry

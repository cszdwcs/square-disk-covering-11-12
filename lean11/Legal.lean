import Diagram
namespace Square11.Geometry
set_option maxHeartbeats 1000000

def Forbidden (g : Diagram) : Prop :=
  ∀ i j, (i=j ∨ g.link (site i) (site j)) →
    ¬ ((g.link (site i) (wall 0) ∧ g.link (site j) (wall 2)) ∨
       (g.link (site i) (wall 1) ∧ g.link (site j) (wall 3)))

theorem sepAxis {u v : Pt} {r : ℝ} (hr : 0 ≤ r) (h : D u v ≤ r^2) :
    u.1-v.1 ≤ r ∧ u.2-v.2 ≤ r ∧ v.1-u.1 ≤ r ∧ v.2-u.2 ≤ r := by
  unfold D at h
  have a := sq_nonneg (u.1-v.1)
  have b := sq_nonneg (u.2-v.2)
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem forbidden {c : Config} {s : ℝ} (cv : Cover c s) (h : s < 1/4) :
    Forbidden (dual c) := by
  intro i j ij t
  have e : (c j).1-(c i).1 ≤ 2*s ∧ (c j).2-(c i).2 ≤ 2*s := by
    rcases ij with rfl|⟨p,pi,pj⟩
    · constructor <;> linarith [cv.1]
    · have a := sepAxis cv.1 (owns cv (show Cell c i p from pi))
      have b := sepAxis cv.1 (owns cv (show Cell c j p from pj))
      constructor <;> linarith
  rcases t with ⟨⟨p,pi,a⟩,⟨q,qj,b⟩⟩|⟨⟨p,pi,a⟩,⟨q,qj,b⟩⟩
  · have a' : p.1 = 0 := a.2
    have b' : q.1 = 1 := b.2
    linarith [sepAxis cv.1 (owns cv (show Cell c i p from pi)),
      sepAxis cv.1 (owns cv (show Cell c j q from qj))]
  · have a' : p.2 = 0 := a.2
    have b' : q.2 = 1 := b.2
    linarith [sepAxis cv.1 (owns cv (show Cell c i p from pi)),
      sepAxis cv.1 (owns cv (show Cell c j q from qj))]

def Legal (g : Diagram) : Prop :=
  Recorded g ∧ Forbidden g ∧
  (∀ i, ¬ g.lt i i) ∧
  (∀ i j, i ≠ j → g.lt i j ∨ g.lt j i) ∧
  (∀ i j k, g.lt i j → g.lt j k → g.lt i k) ∧
  (∀ a b c, g.face a b c → g.link a b ∧ g.link b c ∧ g.link a c) ∧
  (∀ a b c, g.face a b c → g.face b a c ∧ g.face b c a) ∧
  (∀ a b, g.link a b → g.link b a) ∧
  ∃ i, ∀ j, ¬g.link (site i) (wall j)

theorem legal {c : Config} (cl : Clean c 11) {s : ℝ} (cv : Cover c s) (h : s < 1/4) :
    Legal (dual c) := by
  refine ⟨record cl,forbidden cv h,fun i => lt_irrefl _,fun i j m => lt_or_gt_of_ne (xinj cl m),
    fun _ _ _ => lt_trans,?_,?_,?_,?_⟩
  · rintro a b d ⟨p,u,v,w⟩
    exact ⟨⟨p,u,v⟩,⟨p,v,w⟩,⟨p,u,w⟩⟩
  · rintro a b d ⟨p,u,v,w⟩
    exact ⟨⟨p,v,u,w⟩,⟨p,v,w,u⟩⟩
  · rintro a b ⟨p,u,v⟩
    exact ⟨p,v,u⟩
  · obtain ⟨f,_,_,m⟩ := nine c s cv h
    refine ⟨f 8,?_⟩
    rintro j ⟨p,u,v⟩
    have a : OnSide j p := v.2
    have w : boundary p := by
      fin_cases j <;> simp [OnSide] at a <;> simp [boundary,a]
    exact not_lt_of_ge (owns cv (show Cell c (f 8) p from u)) (m p w)

def Satisfies (c : Config) (s : ℝ) (p : Pt) : Vtx → Prop
| .inl i => D p (c i) ≤ s^2
| .inr j => OnSide j p
def Embeds (g : Diagram) (c : Config) (s : ℝ) :=
  ∀ u v w, g.face u v w →
    ∃ p, Q p ∧ Satisfies c s p u ∧ Satisfies c s p v ∧ Satisfies c s p w
theorem embed {c : Config} {s : ℝ} (cv : Cover c s) : Embeds (dual c) c s := by
  have f (u : Vtx) (p : Pt) (h : Touch c u p) : Satisfies c s p u := by
    cases u with
    | inl i => exact owns cv h
    | inr j => exact h.2
  rintro u v w ⟨p,x,y,z⟩
  exact ⟨p,touchQ x,f _ _ x,f _ _ y,f _ _ z⟩

theorem continuous_to_finite (c : Config) (r s : ℝ) (hc : Cover c r)
    (h : r < s) (hs : s < 1/4) :
    ∃ (b : Config) (g : Diagram), Legal g ∧ Embeds g b s ∧ Cover b s ∧
      ∀ i p, Q p → D p (b i) ≤ (s-r)^2+2*(s-r)*2+D p (c i) := by
  obtain ⟨b,cl,cv,near⟩ := cleanCover c r s hc h hs
  exact ⟨b,dual b,legal cl cv hs,embed cv,cv,near⟩
#print axioms continuous_to_finite
end Square11.Geometry

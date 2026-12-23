import Stable
namespace Square11.Geometry
set_option maxHeartbeats 1500000

theorem moveBack {c b : Config} {δ R : ℝ} (h : 0 ≤ R) (e : 0 ≤ δ)
    (cb : ∀ i p, Q p → D p (c i) ≤ δ + D p (b i))
    {u v w : Vtx} (x : Feasible b R u v w) : Feasible c (R+δ) u v w := by
  obtain ⟨p,hp,r⟩ := x
  simp only [score,max_le_iff] at r
  have step (a : Vtx) (h0 : value b a p ≤ R) (e : 0 ≤ δ) : value c a p ≤ R+δ := by
    cases a with
    | inl i =>
      have j := cb i p hp.1
      simp only [value] at h0 ⊢
      linarith only [j,h0]
    | inr j => exact add_nonneg h e
  exact ⟨p,hp,max_le (step u r.1 e) (max_le (step v r.2.1 e) (step w r.2.2 e))⟩

theorem fromEmbed {g : Diagram} {c : Config} {s : ℝ} (h : Embeds g c s)
    {u v w : Vtx} (m : g.face u v w) : Feasible c (s^2) u v w := by
  obtain ⟨p,q,a,b,e⟩ := h u v w m
  have go (i : Vtx) (a : Satisfies c s p i) : permitted i p ∧ value c i p ≤ s^2 := by
    cases i with
    | inl i => exact ⟨True.intro,a⟩
    | inr j => exact ⟨a,sq_nonneg _⟩
  exact ⟨p,⟨q,(go _ a).1,(go _ b).1,(go _ e).1⟩,
    max_le (go _ a).2 (max_le (go _ b).2 (go _ e).2)⟩

theorem original_radius (c : Config) (r : ℝ) (hc : Cover c r) (hr : r < 1/4) :
    ∃ g : {d : Diagram // Legal d}, Embeds g.val (clip c) r := by
  obtain ⟨e,he,stable⟩ := stableAll (clip c) (r^2)
  obtain ⟨s,h,g⟩ := exists_between (show r < min (1/4) (r+e/4) by exact lt_min hr (by linarith))
  rw [lt_min_iff] at g
  have step : 0 < s^2-r^2 := by nlinarith [hc.1]
  have step2 : 2*(s^2-r^2) < e := by
    nlinarith [hc.1,mul_pos (sub_pos.mpr h) (show 0 < 1-s-r by linarith)]
  obtain ⟨b,cl,near⟩ := perturb (clip c) (clipQ c)
    (show 0 < (s^2-r^2)/4 by linarith) 11 le_rfl
  have small (i : Idx) (p : Pt) (q : Q p) :
      D p (b i) ≤ s^2-r^2 + D p (c i) ∧ D p (clip c i) ≤ (r^2+e-s^2)+D p (b i) := by
    obtain ⟨x,X,y,Y⟩ := cl.int i i.isLt
    obtain ⟨a,A,b',B⟩ := clipQ c i
    have f1 := diff1 x.le X.le a A q.1 q.2.1 (near i).1
    have f2 := diff1 y.le Y.le b' B q.2.2.1 q.2.2.2 (near i).2
    have d1 := diff1 a A x.le X.le q.1 q.2.1 ((abs_sub_comm _ _).trans_lt (near i).1)
    have d2 := diff1 b' B y.le Y.le q.2.2.1 q.2.2.2 ((abs_sub_comm _ _).trans_lt (near i).2)
    have v := proj c i p q
    unfold D at v ⊢
    constructor
    · linarith only [f1,f2,v]
    · linarith only [d1,d2,step2]
  have cv : Cover b s := by
    refine ⟨hc.1.trans h.le,?_⟩
    intro p q
    obtain ⟨i,v⟩ := hc.2 p q
    exact ⟨i,by linarith only [v,(small i p q).1]⟩
  refine ⟨⟨dual b,legal cl cv g.1⟩,?_⟩
  intro u v w m
  apply useTriple
  apply stable u v w
  have h0 := moveBack (c:=clip c) (δ:=r^2+e-s^2) (sq_nonneg s) (by linarith)
    (fun i p q => (small i p q).2) (fromEmbed (embed cv) m)
  rwa [show s^2+(r^2+e-s^2)=r^2+e by ring] at h0

#print axioms original_radius
end Square11.Geometry

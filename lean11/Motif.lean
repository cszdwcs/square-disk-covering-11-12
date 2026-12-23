import Action
namespace Square11.Geometry
set_option maxHeartbeats 3000000
def Motif (G : FaceTable) : Prop :=
  G (site 5) (site 6) (wall 1) ∧
  G (site 8) (site 9) (wall 3) ∧
  G (site 0) (site 5) (wall 1) ∧
  G (site 0) (site 4) (wall 0) ∧
  G (site 5) (site 4) (site 10) ∧
  G (site 1) (site 6) (wall 1) ∧
  G (site 1) (site 7) (wall 2) ∧
  G (site 6) (site 7) (site 10) ∧
  G (site 2) (site 8) (wall 3) ∧
  G (site 2) (site 7) (wall 2) ∧
  G (site 8) (site 7) (site 10) ∧
  G (site 3) (site 9) (wall 3) ∧
  G (site 3) (site 4) (wall 0) ∧
  G (site 9) (site 4) (site 10)
theorem motif_contact {G : FaceTable} {c : Config} {s : ℝ} (h : Has G c s) (m : Motif G) :
    Survivor c s := by
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13⟩ := m
  obtain ⟨⟨x0,y0⟩,_,h0a,h0b,h0c⟩ := h (site 5) (site 6) (wall 1) f0
  change y0 = 0 at h0c
  subst y0
  obtain ⟨⟨x1,y1⟩,_,h1a,h1b,h1c⟩ := h (site 8) (site 9) (wall 3) f1
  change y1 = 1 at h1c
  subst y1
  obtain ⟨⟨x2,y2⟩,_,h2a,h2b,h2c⟩ := h (site 0) (site 5) (wall 1) f2
  change y2 = 0 at h2c
  subst y2
  obtain ⟨⟨x3,y3⟩,_,h3a,h3b,h3c⟩ := h (site 0) (site 4) (wall 0) f3
  change x3 = 0 at h3c
  subst x3
  obtain ⟨⟨x4,y4⟩,_,h4a,h4b,h4c⟩ := h (site 5) (site 4) (site 10) f4
  obtain ⟨⟨x5,y5⟩,_,h5a,h5b,h5c⟩ := h (site 1) (site 6) (wall 1) f5
  change y5 = 0 at h5c
  subst y5
  obtain ⟨⟨x6,y6⟩,_,h6a,h6b,h6c⟩ := h (site 1) (site 7) (wall 2) f6
  change x6 = 1 at h6c
  subst x6
  obtain ⟨⟨x7,y7⟩,_,h7a,h7b,h7c⟩ := h (site 6) (site 7) (site 10) f7
  obtain ⟨⟨x8,y8⟩,_,h8a,h8b,h8c⟩ := h (site 2) (site 8) (wall 3) f8
  change y8 = 1 at h8c
  subst y8
  obtain ⟨⟨x9,y9⟩,_,h9a,h9b,h9c⟩ := h (site 2) (site 7) (wall 2) f9
  change x9 = 1 at h9c
  subst x9
  obtain ⟨⟨x10,y10⟩,_,h10a,h10b,h10c⟩ := h (site 8) (site 7) (site 10) f10
  obtain ⟨⟨x11,y11⟩,_,h11a,h11b,h11c⟩ := h (site 3) (site 9) (wall 3) f11
  change y11 = 1 at h11c
  subst y11
  obtain ⟨⟨x12,y12⟩,_,h12a,h12b,h12c⟩ := h (site 3) (site 4) (wall 0) f12
  change x12 = 0 at h12c
  subst x12
  obtain ⟨⟨x13,y13⟩,_,h13a,h13b,h13c⟩ := h (site 9) (site 4) (site 10) f13
  change D (x0,0) (c 5) ≤ s^2 at h0a
  change D (x0,0) (c 6) ≤ s^2 at h0b
  change D (x1,1) (c 8) ≤ s^2 at h1a
  change D (x1,1) (c 9) ≤ s^2 at h1b
  change D (x2,0) (c 0) ≤ s^2 at h2a
  change D (x2,0) (c 5) ≤ s^2 at h2b
  change D (0,y3) (c 0) ≤ s^2 at h3a
  change D (0,y3) (c 4) ≤ s^2 at h3b
  change D (x4,y4) (c 5) ≤ s^2 at h4a
  change D (x4,y4) (c 4) ≤ s^2 at h4b
  change D (x4,y4) (c 10) ≤ s^2 at h4c
  change D (x5,0) (c 1) ≤ s^2 at h5a
  change D (x5,0) (c 6) ≤ s^2 at h5b
  change D (1,y6) (c 1) ≤ s^2 at h6a
  change D (1,y6) (c 7) ≤ s^2 at h6b
  change D (x7,y7) (c 6) ≤ s^2 at h7a
  change D (x7,y7) (c 7) ≤ s^2 at h7b
  change D (x7,y7) (c 10) ≤ s^2 at h7c
  change D (x8,1) (c 2) ≤ s^2 at h8a
  change D (x8,1) (c 8) ≤ s^2 at h8b
  change D (1,y9) (c 2) ≤ s^2 at h9a
  change D (1,y9) (c 7) ≤ s^2 at h9b
  change D (x10,y10) (c 8) ≤ s^2 at h10a
  change D (x10,y10) (c 7) ≤ s^2 at h10b
  change D (x10,y10) (c 10) ≤ s^2 at h10c
  change D (x11,1) (c 3) ≤ s^2 at h11a
  change D (x11,1) (c 9) ≤ s^2 at h11b
  change D (0,y12) (c 3) ≤ s^2 at h12a
  change D (0,y12) (c 4) ≤ s^2 at h12b
  change D (x13,y13) (c 9) ≤ s^2 at h13a
  change D (x13,y13) (c 4) ≤ s^2 at h13b
  change D (x13,y13) (c 10) ≤ s^2 at h13c
  refine ⟨x0,x1,?_,?_,?_,?_⟩
  · refine ⟨x2,y3,x4,y4,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp only [flipX,flipY,halfTurn,D] at h2a ⊢; linarith only [h2a]
    · simp only [flipX,flipY,halfTurn,D] at h2b ⊢; linarith only [h2b]
    · simp only [flipX,flipY,halfTurn,D] at h3a ⊢; linarith only [h3a]
    · simp only [flipX,flipY,halfTurn,D] at h3b ⊢; linarith only [h3b]
    · simp only [flipX,flipY,halfTurn,D] at h0a ⊢; linarith only [h0a]
    · simp only [flipX,flipY,halfTurn,D] at h4a ⊢; linarith only [h4a]
    · simp only [flipX,flipY,halfTurn,D] at h4b ⊢; linarith only [h4b]
    · simp only [flipX,flipY,halfTurn,D] at h4c ⊢; linarith only [h4c]
  · refine ⟨(1-x5),y6,(1-x7),y7,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp only [flipX,flipY,halfTurn,D] at h5a ⊢; linarith only [h5a]
    · simp only [flipX,flipY,halfTurn,D] at h5b ⊢; linarith only [h5b]
    · simp only [flipX,flipY,halfTurn,D] at h6a ⊢; linarith only [h6a]
    · simp only [flipX,flipY,halfTurn,D] at h6b ⊢; linarith only [h6b]
    · simp only [flipX,flipY,halfTurn,D] at h0b ⊢; linarith only [h0b]
    · simp only [flipX,flipY,halfTurn,D] at h7a ⊢; linarith only [h7a]
    · simp only [flipX,flipY,halfTurn,D] at h7b ⊢; linarith only [h7b]
    · simp only [flipX,flipY,halfTurn,D] at h7c ⊢; linarith only [h7c]
  · refine ⟨(1-x8),(1-y9),(1-x10),(1-y10),?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp only [flipX,flipY,halfTurn,D] at h8a ⊢; linarith only [h8a]
    · simp only [flipX,flipY,halfTurn,D] at h8b ⊢; linarith only [h8b]
    · simp only [flipX,flipY,halfTurn,D] at h9a ⊢; linarith only [h9a]
    · simp only [flipX,flipY,halfTurn,D] at h9b ⊢; linarith only [h9b]
    · simp only [flipX,flipY,halfTurn,D] at h1a ⊢; linarith only [h1a]
    · simp only [flipX,flipY,halfTurn,D] at h10a ⊢; linarith only [h10a]
    · simp only [flipX,flipY,halfTurn,D] at h10b ⊢; linarith only [h10b]
    · simp only [flipX,flipY,halfTurn,D] at h10c ⊢; linarith only [h10c]
  · refine ⟨x11,(1-y12),x13,(1-y13),?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp only [flipX,flipY,halfTurn,D] at h11a ⊢; linarith only [h11a]
    · simp only [flipX,flipY,halfTurn,D] at h11b ⊢; linarith only [h11b]
    · simp only [flipX,flipY,halfTurn,D] at h12a ⊢; linarith only [h12a]
    · simp only [flipX,flipY,halfTurn,D] at h12b ⊢; linarith only [h12b]
    · simp only [flipX,flipY,halfTurn,D] at h1b ⊢; linarith only [h1b]
    · simp only [flipX,flipY,halfTurn,D] at h13a ⊢; linarith only [h13a]
    · simp only [flipX,flipY,halfTurn,D] at h13b ⊢; linarith only [h13b]
    · simp only [flipX,flipY,halfTurn,D] at h13c ⊢; linarith only [h13c]
#print axioms motif_contact
end Square11.Geometry

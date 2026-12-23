import Region
namespace Square11.Root
noncomputable section
set_option maxHeartbeats 9000000
def conf (x : V) (i : Fin 11) : Pt :=
  match i.val with
  | 0 => A x
  | 1 => B x
  | 2 => E x
  | 3 => K
  | 4 => flipX (A x)
  | 5 => flipX (B x)
  | 6 => flipX (E x)
  | 7 => flipY (A x)
  | 8 => flipY (B x)
  | 9 => halfTurn (A x)
  | _ => halfTurn (B x)
theorem exactCover (x : V) (b : Near x) (h : RootEq x) (r : ℝ)
    (hr : 0 < r) (e : r^2=x 9) : Cover (conf x) r := by
  refine ⟨hr.le,?_⟩
  rintro p ⟨l,u,t,v⟩
  rw [e]
  by_cases w : p.1 ≤ 1/2 <;> by_cases z : p.2 ≤ 1/2
  · have q := quarterExact x b h p (by linarith) (by linarith) (by linarith) (by linarith)
    rcases q with q|q|q|q
    · refine ⟨0,?_⟩;simp only [D,conf,flipX,flipY,halfTurn,E,K] at q ⊢;linarith only [q]
    · refine ⟨1,?_⟩;simp only [D,conf,flipX,flipY,halfTurn,E,K] at q ⊢;linarith only [q]
    · refine ⟨2,?_⟩;simp only [D,conf,flipX,flipY,halfTurn,E,K] at q ⊢;linarith only [q]
    · refine ⟨3,?_⟩;simp only [D,conf,flipX,flipY,halfTurn,E,K] at q ⊢;linarith only [q]
  · have q := quarterExact x b h (flipY p) (by simp only [flipX,flipY,halfTurn] <;> linarith) (by simp only [flipX,flipY,halfTurn] <;> linarith) (by simp only [flipX,flipY,halfTurn] <;> linarith) (by simp only [flipX,flipY,halfTurn] <;> linarith)
    rcases q with q|q|q|q
    · refine ⟨7,?_⟩;simp only [D,conf,flipX,flipY,halfTurn,E,K] at q ⊢;linarith only [q]
    · refine ⟨8,?_⟩;simp only [D,conf,flipX,flipY,halfTurn,E,K] at q ⊢;linarith only [q]
    · refine ⟨2,?_⟩;simp only [D,conf,flipX,flipY,halfTurn,E,K] at q ⊢;linarith only [q]
    · refine ⟨3,?_⟩;simp only [D,conf,flipX,flipY,halfTurn,E,K] at q ⊢;linarith only [q]
  · have q := quarterExact x b h (flipX p) (by simp only [flipX,flipY,halfTurn] <;> linarith) (by simp only [flipX,flipY,halfTurn] <;> linarith) (by simp only [flipX,flipY,halfTurn] <;> linarith) (by simp only [flipX,flipY,halfTurn] <;> linarith)
    rcases q with q|q|q|q
    · refine ⟨4,?_⟩;simp only [D,conf,flipX,flipY,halfTurn,E,K] at q ⊢;linarith only [q]
    · refine ⟨5,?_⟩;simp only [D,conf,flipX,flipY,halfTurn,E,K] at q ⊢;linarith only [q]
    · refine ⟨6,?_⟩;simp only [D,conf,flipX,flipY,halfTurn,E,K] at q ⊢;linarith only [q]
    · refine ⟨3,?_⟩;simp only [D,conf,flipX,flipY,halfTurn,E,K] at q ⊢;linarith only [q]
  · have q := quarterExact x b h (halfTurn p) (by simp only [flipX,flipY,halfTurn] <;> linarith) (by simp only [flipX,flipY,halfTurn] <;> linarith) (by simp only [flipX,flipY,halfTurn] <;> linarith) (by simp only [flipX,flipY,halfTurn] <;> linarith)
    rcases q with q|q|q|q
    · refine ⟨9,?_⟩;simp only [D,conf,flipX,flipY,halfTurn,E,K] at q ⊢;linarith only [q]
    · refine ⟨10,?_⟩;simp only [D,conf,flipX,flipY,halfTurn,E,K] at q ⊢;linarith only [q]
    · refine ⟨6,?_⟩;simp only [D,conf,flipX,flipY,halfTurn,E,K] at q ⊢;linarith only [q]
    · refine ⟨3,?_⟩;simp only [D,conf,flipX,flipY,halfTurn,E,K] at q ⊢;linarith only [q]
#print axioms exactCover
end
end Square11.Root

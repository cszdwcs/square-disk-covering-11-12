import Sound
import Upper
import Marks

namespace Square11
inductive Book where
  | leaf : Packet.Records → Book
  | pair : Book → Book → Book
def Book.Checked : Book → Prop
  | .leaf l => Packet.Pass l
  | .pair l r => l.Checked ∧ r.Checked
def Book.Realized (s : ℝ) : Book → Prop
  | .leaf l => Packet.Fits l s
  | .pair a b => a.Realized s ∨ b.Realized s
theorem Book.reject (t : Book) (checked : t.Checked) (s : ℝ) (hs : 0 ≤ s)
    (hit : t.Realized s) : (21251650:ℝ)/100000000 < s := by
  induction t with
  | leaf l => exact Packet.ruledOut l checked s hs hit
  | pair l r lProof rProof =>
    rw [Book.Checked] at checked
    rw [Book.Realized] at hit
    exact hit.elim (lProof checked.1) (rProof checked.2)

-- Labels 0,1 are the constants, 2+2i,3+2i are the two coordinates of site i.
def SitesFit (c : Fin 11 → Pt) (s : ℝ) (l : List Nat) : Prop :=
  ∃ X : Nat → ℝ, X 0 = 0 ∧ X 1 = 1 ∧
    (∀ i : Fin 11, X (2+2*i.val) = (c i).1 ∧ X (3+2*i.val) = (c i).2) ∧
    ∀ p ∈ l, (X (Packet.x p)-X (Packet.u p))^2 +
      (X (Packet.y p)-X (Packet.v p))^2 ≤ s^2

def Book.Named (c : Fin 11 → Pt) (s : ℝ) : Book → Prop
  | .leaf l => ∃ row ∈ l, SitesFit c s row.1
  | .pair a b => a.Named c s ∨ b.Named c s
theorem Book.forget (t : Book) (c : Fin 11 → Pt) (s : ℝ) (z : t.Named c s) :
    t.Realized s := by
  induction t with
  | leaf l =>
    rw [Book.Named] at z
    obtain ⟨row,hin,X,u,v,_,eq⟩ := z
    exact ⟨row,hin,X,u,v,eq⟩
  | pair a b la lb =>
    rw [Book.Named] at z
    rw [Book.Realized]
    exact Or.imp la lb z

-- The reduction below is intentionally a separate, outstanding proposition.
def BoundaryReduction (t : Book) : Prop :=
  ∀ (c : Fin 11 → Pt) (r : ℝ), Cover c r →
  ∀ s : ℝ, r < s → s < (21251650:ℝ)/100000000 →
    ∃ b : Fin 11 → Pt, Cover b s ∧
      (∃ σ : Fin 11 ≃ Fin 11, ∃ g : Pt → Pt,
        (∀ p q, D (g p) (g q) = D p q) ∧ (∀ p, Q p ↔ Q (g p)) ∧
        ∀ i : Fin 11, ∀ p : Pt, Q p →
        D (g p) (b (σ i)) ≤ (s-r)^2 + 2*(s-r)*2 + D p (c i)) ∧
      (Survivor b s ∨ t.Named b s)
 
theorem deriveLower (t : Book) (ok : t.Checked) (red : BoundaryReduction t)
    (c : Fin 11 → Pt) (r : ℝ) (h : Cover c r) : lower ≤ r := by
  by_contra! bad
  have hτ : lower < (21251650:ℝ)/100000000 := by norm_num [lower]
  let s := (r+lower)/2
  have hs : r < s := by dsimp [s];linarith
  have hd : s < lower := by dsimp [s];linarith
  obtain ⟨b,hb,_,hz⟩ := red c r h s hs (lt_trans hd hτ)
  rcases hz with hfit|z
  · exact (not_lt_of_ge hd.le) (survivorLower b s hb.1 hfit)
  · exact (not_lt_of_ge (lt_trans hd hτ).le) (t.reject ok s (h.1.trans hs.le) (t.forget b s z))

theorem bracket_width : rad-lower = (1:ℝ)/10^38 := by norm_num [rad,lower,scale]

#print axioms deriveLower
#print axioms bracket_width
end Square11

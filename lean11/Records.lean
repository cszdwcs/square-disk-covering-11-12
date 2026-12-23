import Tracks
import KeySound
namespace Square11.Geometry.Scan
noncomputable section
open Classical
set_option maxHeartbeats 1800000
variable {g : Diagram} {n : ℕ} {E : Fin n → Event} {f : Frame g}
variable {a b c i j k : Idx}
variable {T : Finset (Fin n)} {π : Idx ≃ Idx} {s : Board}
open Engine
variable {y : Mask} {r : Rows} {G : FaceTable}
def PermFaces (G : FaceTable) := ∀ a b c, G a b c → G b a c ∧ G b c a
def ValidBits (G : FaceTable) (f : ℕ) :=
  ∀ a b c : ℕ, a<15 → b<15 → c<15 → f.testBit (256*a+16*b+c)=true →
    G (node a) (node b) (node c)

def Records (s : Board) (y : Mask) (r : Rows) :=
  ∀ G : FaceTable, PermFaces G → Border G r →
    (∀ a b c, s.seen a b c → G (site a) (site b) (site c)) → ValidBits G y.f

theorem nodeIdx (i : Idx) : node i.val = site i := by simp [node,i.isLt]

theorem faceBit (h : PermFaces G) (e : G (site i) (site j) (site k))
    {a b c : ℕ} (ha : a<15) (hb : b<15) (hc : c<15)
    (v : (faces i.val j.val k.val).testBit (256*a+16*b+c) = true) :
    G (node a) (node b) (node c) := by
  have decode (x y z : Idx) (m : 256*x.val+16*y.val+z.val=256*a+16*b+c) :
      a=x.val ∧ b=y.val ∧ c=z.val := by
    have u : a=x.val := by omega
    have d : b=y.val := by omega
    exact ⟨u,d,by omega⟩
  simp only [faces,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at v
  rcases v with v|v
  · obtain ⟨rfl,rfl,rfl⟩ := decode _ _ _ v
    simpa only [nodeIdx] using e
  · obtain ⟨rfl,rfl,rfl⟩ := decode _ _ _ v
    simpa only [nodeIdx] using (h _ _ _ e).1

theorem Records.push (d : Records s y r) :
    Records (s.push i j k) (Engine.push y i.val j.val k.val) r := by
  intro G h b p a z c ha hz hc v
  have e := p i j k (Or.inr ⟨rfl,rfl,rfl⟩)
  have e' := (h _ _ _ e).2
  simp only [Engine.push,Engine.tri,Nat.testBit_or,Bool.or_eq_true] at v
  rcases v with v|((v|v)|v)
  · exact d _ h b (fun _ _ _ w => p _ _ _ (Or.inl w)) _ _ _ ha hz hc v
  · exact faceBit h e ha hz hc v
  · exact faceBit h e' ha hz hc v
  · exact faceBit h (h _ _ _ e').2 ha hz hc v

theorem permWitness {p r : ℕ} (ok : undo p r = true) :
    ∃ σ : Idx ≃ Idx, ∀ i : Idx, (σ i).val = pm p i.val := by
  have val (i : Idx) (q : ℕ) : (lut q i).val = pm q i.val := by simp [lut,pm,i.isLt]
  have inv (i : Idx) : lut r (lut p i) = i := by
    apply Fin.ext
    rw [val,val]
    exact beq_iff_eq.mp (List.all_eq_true.mp ok i.val (List.mem_range.mpr i.isLt))
  have inj : Function.Injective (lut p) :=
    fun i k v => (inv i).symm.trans ((congrArg (lut r) v).trans (inv k))
  exact ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩),
    fun i => val i p⟩

theorem bitLeaf {f w p q : ℕ} (v : ValidBits G f) (ok : leaf f w p q=true) :
    ∃ σ : Idx ≃ Idx, HasKey (Relabel G σ id) w := by
  simp only [leaf,Bool.and_eq_true] at ok
  obtain ⟨u,d⟩ := ok
  obtain ⟨σ,e⟩ := permWitness u
  have eq (x : ℕ) : Sum.map σ (id : Wall → Wall) (node x) = node (pm p x) := by
    by_cases m : x < 11
    · rw [←e ⟨x,m⟩,nodeIdx];simp [node,m,site]
    · simp [node,pm,m,wall]
  refine ⟨σ,fun j => ?_⟩
  have z := List.all_eq_true.mp d j.val (List.mem_range.mpr j.isLt)
  simp only [atFace,Bool.and_eq_true,decide_eq_true_eq] at z
  simp only [Such,triKey,Relabel,eq]
  exact v _ _ _ z.1.1.2 z.1.2 z.2 z.1.1.1
#print axioms Records.push
#print axioms bitLeaf
end
end Square11.Geometry.Scan

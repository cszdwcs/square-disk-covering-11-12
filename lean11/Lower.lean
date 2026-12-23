import Base
namespace Square11
set_option maxHeartbeats 4000000
def Contact (A B E K : Pt) (m r : ℝ) : Prop :=
  ∃ s t p q : ℝ,
    D A (s,0) ≤ r^2 ∧ D B (s,0) ≤ r^2 ∧
    D A (0,t) ≤ r^2 ∧ D E (0,t) ≤ r^2 ∧
    D B (m,0) ≤ r^2 ∧ D B (p,q) ≤ r^2 ∧
    D E (p,q) ≤ r^2 ∧ D K (p,q) ≤ r^2

theorem projection (a b x y r h : ℝ) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (hf : a^2+b^2 ≤ h^2) (hd : x^2+y^2 ≤ r^2) : a*x+b*y ≤ h*r := by
  have e : (a*x+b*y)^2 + (a*y-b*x)^2 = (a^2+b^2)*(x^2+y^2) := by ring
  have l := mul_le_mul hf hd (add_nonneg (sq_nonneg x) (sq_nonneg y)) (sq_nonneg h)
  by_contra! hc
  nlinarith [sq_nonneg (a*y-b*x), mul_pos (sub_pos.mpr hc)
    (show 0 < a*x+b*y+h*r by linarith [mul_nonneg hh hr])]

theorem motif (A B E K : Pt) (m r : ℝ) (hr : 0 ≤ r) (hc : Contact A B E K m r) :
    38833547466930719421008010796775273392920068234 * E.2 + 19560256497680843545825389831712853950883442591 * K.1 + 15000423263078561378358983416838170430839276371 * K.2 + 16931887304572252460774464997141202859036333188 * m ≤ 212516016493183845870122839809844423773334618455 * r := by
  obtain ⟨s,t,p,q,d0,d1,d2,d3,d4,d5,d6,d7⟩ := hc
  simp only [D] at *
  have e0 := projection (-12324663340802224937634780731967870393900804227) (20299923627850356388106044691664128944780857519) (A.1-s) (A.2-0) r 23748352064104815160397450688720206212658399486 hr (by norm_num) (by norm_num) d0
  have e1 := projection (12324663340802224937634780731967870393900804227) (14126608635391408553396920478779975418697111492) (B.1-s) (B.2-0) r 18747223741173768108116710446933945397943705198 hr (by norm_num) (by norm_num) d1
  have e2 := projection (12324663340802224937634780731967870393900804227) (-20299923627850356388106044691664128944780857519) (A.1-0) (A.2-t) r 23748352064104815160397450688720206212658399486 hr (by norm_num) (by norm_num) d2
  have e3 := projection (24167480461450871068965074096886186416018971552) (20299923627850356388106044691664128944780857519) (E.1-0) (E.2-t) r 31561907596835251849745079098840178276116075088 hr (by norm_num) (by norm_num) d3
  have e4 := projection (-16931887304572252460774464997141202859036333188) (19407438466767515857864029043169339460281375594) (B.1-m) (B.2-0) r 25755338777350657933818645649602357581825500642 hr (by norm_num) (by norm_num) d4
  have e5 := projection (4607223963770027523139684265173332465135528961) (-33534047102158924411260949521949314878978487086) (B.1-p) (B.2-q) r 33849059480318654190164202466521305189277515571 hr (by norm_num) (by norm_num) d5
  have e6 := projection (-24167480461450871068965074096886186416018971552) (18533623839080363032901966105111144448139210715) (E.1-p) (E.2-q) r 30455907874550998884170150601741247494012047454 hr (by norm_num) (by norm_num) d6
  have e7 := projection (19560256497680843545825389831712853950883442591) (15000423263078561378358983416838170430839276371) (K.1-p) (K.2-q) r 24649874894744884583313150168764977408842975530 hr (by norm_num) (by norm_num) d7
  linarith only [e0,e1,e2,e3,e4,e5,e6,e7]

def flipX (p : Pt) : Pt := (1-p.1,p.2)
def flipY (p : Pt) : Pt := (p.1,1-p.2)
def halfTurn (p : Pt) : Pt := (1-p.1,1-p.2)
def Survivor (c : Fin 11 → Pt) (r : ℝ) : Prop :=
  ∃ m t : ℝ,
  Contact (c 0) (c 5) (c 4) (c 10) m r ∧
  Contact (flipX (c 1)) (flipX (c 6)) (flipX (c 7)) (flipX (c 10)) (1-m) r ∧
  Contact (halfTurn (c 2)) (halfTurn (c 8)) (halfTurn (c 7)) (halfTurn (c 10)) (1-t) r ∧
  Contact (flipY (c 3)) (flipY (c 9)) (flipY (c 4)) (flipY (c 10)) t r

noncomputable def lower : ℝ := 21251601649318384587012283980984442377 / 10^38
theorem survivorLower (c : Fin 11 → Pt) (r : ℝ) (hr : 0 ≤ r) (h : Survivor c r) : lower < r := by
  obtain ⟨m,t,a,b,d,e⟩ := h
  have l1 := motif _ _ _ _ _ _ hr a
  have l2 := motif _ _ _ _ _ _ hr b
  have l3 := motif _ _ _ _ _ _ hr d
  have l4 := motif _ _ _ _ _ _ hr e
  simp only [flipX,flipY,halfTurn] at l2 l3 l4
  unfold lower
  linarith only [l1,l2,l3,l4]
#print axioms motif
#print axioms survivorLower
end Square11

import GlueModels

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.EventFrame
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
variable {F X : Type} [Fld F] {G : X → X → F} {q : X → X} {u v x y : X} {a b c t : F}

/-- Pair generation at the level of the comparison rows. No linear
    operations, dimension, basis or even equality test on X is used. -/
def Generated (G : X → X → F) (q : X → X) (u v : X) :=
  ∀ x y, G (q x) y =
    G x v * G u y + -(G x u * G v y) + (G u v + -G v u) * G x y

theorem pair_transpose (her : ∀ x y, (G x y)† = G y x) (gen : Generated G q u v)
    (x y : X) : G (q x) y = -G x (q y) := by
  rw [←her (q y) x,gen,gen,cjA,cjA,cjN,cjM,cjM,cjM,cjA,cjN]
  rw [her,her,her,her,her,her,her]
  fring

theorem acted_multiple (gen : Generated G q u v)
    (sc : ∀ z, G x z = t * G y z) (w : X) : G (q x) w = t * G (q y) w := by
  rw [gen,gen,sc,sc,sc]
  fring

theorem contact_scalar (test : ∀ t : F, t*a = -𝟙 ↔ t*b = -𝟙) : a=b := by
  have pin {j k : F} (nz : j≠𝟘) (probe : ∀ t : F, t*j = -𝟙 → t*k = -𝟙) : j=k := by
    have left : -Fld.inv j * j= -𝟙 := by rw [neg_mul,mulC,mulI nz]
    have n : -Fld.inv j ≠ 𝟘 := fun z => neg_one_ne_zero (left.symm.trans (by rw [z,zero_mul]))
    exact mul_cancel n (left.trans (probe _ left).symm)
  rcases Fld.dec a 𝟘 with za|na
  · rcases Fld.dec b 𝟘 with zb|nb
    · exact za.trans zb.symm
    exact (pin nb (fun t => (test t).mpr)).symm
  exact pin na (fun t => (test t).mp)

/-- Separate old contacts by scaling their first input. No information
    about the remaining labels or the exponent of a kernel is needed. -/
theorem recover_gram (gen : Generated G q u v)
    (rays : ∀ (x : X) (t : F), ∃ w, ∀ z, G w z=t*G x z)
    (old : ∀ x y, G (q x) (q y)= -𝟙 ↔ G x y= -𝟙) (x y : X) :
    G (q x) (q y) = G x y := by
  apply contact_scalar
  intro t
  obtain ⟨w,row⟩ := rays x t
  have test := old w y
  rw [acted_multiple gen row,row] at test
  exact test

theorem event_square (her : ∀ x y, (G x y)† = G y x) (gen : Generated G q u v)
    (iso : ∀ x y, G (q x) (q y)=G x y) (x y : X) :
    G (q (q x)) y = -G x y := by rw [pair_transpose her gen,iso]

theorem shift_anchor (gen : Generated G q u v) :
    G (q u) u = two*(G u v + -G v u)*G u u := by
  rw [gen]
  fring [two]

#print axioms Generated
#print axioms pair_transpose
#print axioms acted_multiple
#print axioms contact_scalar
#print axioms recover_gram
#print axioms event_square
#print axioms shift_anchor
end Concise.FieldModel.EventFrame

import ReturnTriangleBase


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

open Concise.ClaudeModel Concise.ClaudeModel.Fld
variable {B₀ : Type} [Fld B₀]

/-- The two possibilities with the same trace and norm are exactly
    conjugates. This argument also covers coincident roots. -/
theorem tg_gram_roots {u v : B₀} (t : u + u† = v + v†) (m : u*u† = v*v†) :
    u = v ∨ u = v† := by
  have zero : (u + -v)*(u + -v†) = 𝟘 := by
    calc
      _ = u*u + -(u*(v + v†)) + v*v† := by fring
      _ = u*u + -(u*(u + u†)) + u*u† := by rw [← t,← m]
      _ = 𝟘 := by fring
  have sub {w : B₀} (e : u + -w = 𝟘) : u = w :=
    (neg_unique ((addC _ _).trans e)).trans (neg_neg _)
  cases Fld.dec (u + -v) 𝟘 with
  | inl e => exact .inl (sub e)
  | inr e =>
    exact .inr (sub (Concise.ClaudeModel.mul_cancel e (zero.trans (mul_zero _).symm)))

theorem tg_gram_inv {u v : B₀} (a : u ≠ 𝟘) (b : v ≠ 𝟘) :
    Fld.inv (u*v) = Fld.inv u * Fld.inv v := by
  have n := Concise.ClaudeModel.mul_ne a b
  apply Concise.ClaudeModel.mul_cancel n
  calc
    _ = 𝟙 := mulI n
    _ = u * Fld.inv u * (v * Fld.inv v) := by rw [mulI a,mulI b,mul1]
    _ = _ := by fring

theorem tg_gram_diag (s : Bool) (x y z : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘) (c : tg_form s z z ≠ 𝟘) :
    tg_diag s x y z ≠ 𝟘 :=
  Concise.ClaudeModel.mul_ne (Concise.ClaudeModel.mul_ne a b) c

/-- On a legal triangle the common denominator is fixed by conjugation. -/
theorem tg_gram_inv_star (s : Bool) (x y z : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘) (c : tg_form s z z ≠ 𝟘) :
    (Fld.inv (tg_diag s x y z))† = Fld.inv (tg_diag s x y z) := by
  have d := tg_gram_diag s x y z a b c
  have star : (tg_diag s x y z)† = tg_diag s x y z := by
    unfold tg_diag
    rw [cjM,cjM,tg_star,tg_star,tg_star]
  have eq := congrArg Fld.conj (mulI d)
  rw [cjM,star,cj1] at eq
  exact Concise.ClaudeModel.mul_cancel d (eq.trans (mulI d).symm)

theorem tg_gram_omega_star (s : Bool) (x y z : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘) (c : tg_form s z z ≠ 𝟘) :
    (tg_omega s x y z)† =
      tg_form s y x * tg_form s z y * tg_form s x z * Fld.inv (tg_diag s x y z) := by
  unfold tg_omega
  rw [cjM,cjM,cjM,tg_star,tg_star,tg_star,tg_gram_inv_star s x y z a b c]

/-- The product of the three pair readings fixes the norm of the
    normalized cyclic product. No mixed pairing must be nonzero. -/
theorem tg_omega_norm (s : Bool) (x y z : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘) (c : tg_form s z z ≠ 𝟘) :
    tg_omega s x y z * (tg_omega s x y z)† = tg_eta s x y * tg_eta s y z * tg_eta s z x := by
  rw [tg_gram_omega_star s x y z a b c]
  unfold tg_omega tg_diag tg_eta
  rw [tg_star,tg_star,tg_star,tg_gram_inv (Concise.ClaudeModel.mul_ne a b) c,
    tg_gram_inv a b,tg_gram_inv b c,tg_gram_inv c a]
  fring

theorem tg_gram_pad {p q d : B₀} (u : B₀) (a : p ≠ 𝟘) (b : d ≠ 𝟘) (eq : p*q = d) :
    u * Fld.inv p = u * q * Fld.inv d := by
  apply Concise.ClaudeModel.mul_cancel b
  calc
    _ = u*q*(p*Fld.inv p) := by rw [← eq]; fring
    _ = u*q*(d*Fld.inv d) := by rw [mulI a,mulI b]
    _ = _ := by fring

/-- The six-term determinant reduces to three pair readings and the
    trace of one cyclic product, with either sign of the affine form. -/
theorem tg_gram_identity (s : Bool) (x y z : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘) (c : tg_form s z z ≠ 𝟘) :
    tg_det s x y z = 𝟙 + -tg_eta s x y + -tg_eta s y z + -tg_eta s z x +
      tg_omega s x y z + (tg_omega s x y z)† := by
  have d := tg_gram_diag s x y z a b c
  have xy : tg_form s x x * tg_form s y y * tg_form s z z = tg_diag s x y z := rfl
  have yz : tg_form s y y * tg_form s z z * tg_form s x x = tg_diag s x y z := by
    fring [tg_diag]
  have zx : tg_form s z z * tg_form s x x * tg_form s y y = tg_diag s x y z := by
    fring [tg_diag]
  rw [tg_gram_omega_star s x y z a b c]
  unfold tg_det tg_gram tg_omega tg_eta
  rw [tg_star,tg_star,tg_star,
    tg_gram_pad _ (Concise.ClaudeModel.mul_ne a b) d xy,
    tg_gram_pad _ (Concise.ClaudeModel.mul_ne b c) d yz,
    tg_gram_pad _ (Concise.ClaudeModel.mul_ne c a) d zx,← mulI d]
  fring

/-- The trace is the self-adjoint scalar ω + ω†, so no division by two
    or external real-part operation is needed. -/
theorem tg_gram_trace (s : Bool) (x y z : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘) (c : tg_form s z z ≠ 𝟘) :
    tg_det s x y z = 𝟙 + -tg_eta s x y + -tg_eta s y z + -tg_eta s z x +
      (tg_omega s x y z + (tg_omega s x y z)†) :=
  (tg_gram_identity s x y z a b c).trans (addA _ _ _)

/-- Once the pair packet agrees, equality of the trace is both necessary
    and sufficient for equality of the normalized determinant. -/
theorem tg_gram_pair_iff (s : Bool) (x y z x' y' z' : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘) (c : tg_form s z z ≠ 𝟘)
    (a' : tg_form s x' x' ≠ 𝟘) (b' : tg_form s y' y' ≠ 𝟘) (c' : tg_form s z' z' ≠ 𝟘)
    (xy : tg_eta s x y = tg_eta s x' y') (yz : tg_eta s y z = tg_eta s y' z')
    (zx : tg_eta s z x = tg_eta s z' x') :
    tg_det s x y z = tg_det s x' y' z' ↔
      tg_omega s x y z + (tg_omega s x y z)† =
        tg_omega s x' y' z' + (tg_omega s x' y' z')† := by
  rw [tg_gram_trace s x y z a b c,tg_gram_trace s x' y' z' a' b' c',xy,yz,zx]
  exact ⟨fun h => Fld.add_cancel h,fun h => by rw [h]⟩

/-- With the three pair readings fixed, the determinant classifies the
    cyclic product up to conjugation. -/
theorem tg_gram_orbit_iff (s : Bool) (x y z x' y' z' : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘) (c : tg_form s z z ≠ 𝟘)
    (a' : tg_form s x' x' ≠ 𝟘) (b' : tg_form s y' y' ≠ 𝟘) (c' : tg_form s z' z' ≠ 𝟘)
    (xy : tg_eta s x y = tg_eta s x' y') (yz : tg_eta s y z = tg_eta s y' z')
    (zx : tg_eta s z x = tg_eta s z' x') :
    tg_det s x y z = tg_det s x' y' z' ↔
      tg_omega s x y z = tg_omega s x' y' z' ∨ tg_omega s x y z = (tg_omega s x' y' z')† := by
  refine (tg_gram_pair_iff s x y z x' y' z' a b c a' b' c' xy yz zx).trans ?_
  constructor
  · intro h
    apply tg_gram_roots h
    rw [tg_omega_norm s x y z a b c,tg_omega_norm s x' y' z' a' b' c',xy,yz,zx]
  rintro (h|h)
  · rw [h]
  rw [h,cjJ,addC]

/-- At the marked origin the unnormalized determinant is the norm of
    the two-by-two area determinant, independently of the sign. -/
theorem tg_base_gram (s : Bool) (x y : Pt B₀) :
    tg_gram s po x y = det x y * (det x y)† := by
  unfold tg_gram tg_diag
  rw [tg_left,tg_left,tg_left,tg_right,tg_right]
  cases s <;> dsimp only [tg_form] <;> fring [Concise.ClaudeModel.h,det]

#print axioms tg_gram_roots
#print axioms tg_gram_inv
#print axioms tg_gram_diag
#print axioms tg_gram_inv_star
#print axioms tg_gram_omega_star
#print axioms tg_omega_norm
#print axioms tg_gram_pad
#print axioms tg_gram_identity
#print axioms tg_gram_trace
#print axioms tg_gram_pair_iff
#print axioms tg_gram_orbit_iff
#print axioms tg_base_gram
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

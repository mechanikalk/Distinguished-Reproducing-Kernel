import ReturnTriangleData
import ReturnTriangleGram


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
open Concise.FieldModel (model_grid model_plus model_times model_adjoint)

/-- At the origin, the area norm and the overlap norm sum to the
    product of the two radial norms. This holds for both signs. -/
theorem tg_data_lagrange (s : Bool) (x y : Pt B₀) :
    tg_gram s po x y + Concise.ClaudeModel.h x y * (Concise.ClaudeModel.h x y)† =
      Concise.ClaudeModel.h x x * Concise.ClaudeModel.h y y := by
  rw [tg_base_gram]
  fring [Concise.ClaudeModel.h,det]

theorem tg_data_no (s : Bool) : tg_form s (po : Pt B₀) po ≠ 𝟘 := by
  rw [tg_left]
  exact Fld.one_ne_zero

theorem tg_data_inv_live (s : Bool) (x y : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘) :
    Fld.inv (tg_diag s po x y) ≠ 𝟘 := by
  have eq := mulI (tg_gram_diag s po x y (tg_data_no s) a b)
  intro z
  exact Fld.one_ne_zero (eq.symm.trans (by rw [z,mul_zero]))

theorem tg_data_nondegenerate (s : Bool) (x y : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘) (d : det x y ≠ 𝟘) :
    tg_det s po x y ≠ 𝟘 := by
  unfold tg_det
  rw [tg_base_gram]
  exact Concise.ClaudeModel.mul_ne (Concise.ClaudeModel.mul_ne d (cj_ne d))
    (tg_data_inv_live s x y a b)

/-- For equal radii the normalized Gram determinant measures exactly
    the missing overlap norm, on either non-null domain. -/
theorem tg_data_overlap_iff (s : Bool) (x y u v : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘)
    (xu : Concise.ClaudeModel.h x x = Concise.ClaudeModel.h u u)
    (yv : Concise.ClaudeModel.h y y = Concise.ClaudeModel.h v v) :
    tg_det s po x y = tg_det s po u v ↔
    Concise.ClaudeModel.h x y * (Concise.ClaudeModel.h x y)† =
      Concise.ClaudeModel.h u v * (Concise.ClaudeModel.h u v)† := by
  have same : tg_diag s po u v = tg_diag s po x y := by
    unfold tg_diag
    rw [← tg_data_diag s x u xu,← tg_data_diag s y v yv]
  have total := tg_data_lagrange s x y
  rw [xu,yv,← tg_data_lagrange s u v] at total
  unfold tg_det
  rw [same]
  constructor
  · intro e
    rw [mulC (tg_gram s po x y),mulC (tg_gram s po u v)] at e
    rw [Concise.ClaudeModel.mul_cancel (tg_data_inv_live s x y a b) e] at total
    exact Fld.add_cancel total
  intro e
  rw [e,addC (tg_gram s po x y),addC (tg_gram s po u v)] at total
  rw [Fld.add_cancel total]

/-- The two triangles in the side-reading example are nondegenerate.
    Their determinants differ for both signs, and for the chosen sign
    the cyclic products belong to different conjugation orbits. -/
theorem tg_data_distinct (i : B₀) (sk : i† = -i) (sq : i*i = -𝟙) (b : Bool) :
    ∃ x y z : Pt B₀, Projective.pairing Concise.ClaudeModel.Q pe x y po ∧
      ¬ Projective.pairing Concise.ClaudeModel.Q pe x z po ∧
      (∀ s : Bool, tg_side Concise.ClaudeModel.Q pe s po x po x ∧
        tg_side Concise.ClaudeModel.Q pe s po y po z ∧
        Projective.domain Concise.ClaudeModel.Q pe s x y ∧
        Projective.domain Concise.ClaudeModel.Q pe s x z) ∧
      tg_side Concise.ClaudeModel.Q pe b x y x z ∧
      (∀ s, tg_det s po x y ≠ 𝟘 ∧ tg_det s po x z ≠ 𝟘 ∧
        tg_det s po x y ≠ tg_det s po x z) ∧
      ¬ (tg_omega b po x y = tg_omega b po x z ∨
        tg_omega b po x y = (tg_omega b po x z)†) := by
  obtain ⟨x,y,z,xy,xz,yy,zz,hx,unit,d,e⟩ := tg_example i sk sq b
  obtain ⟨l,r,radii,side⟩ := tg_data_readings b x y z xy xz yy zz hx unit
  have nx (s) := tg_data_live x s (hx s)
  have ny (s) : tg_form s y y ≠ 𝟘 := by rw [tg_data_diag s y x yy]; exact nx s
  have nz (s) : tg_form s z z ≠ 𝟘 := by rw [tg_data_diag s z x zz]; exact nx s
  have gap (s) : tg_det s po x y ≠ tg_det s po x z := by
    intro h
    have bad := (tg_data_overlap_iff s x y x z (nx s) (ny s) rfl (yy.trans zz.symm)).mp h
    rw [xy,zero_mul] at bad
    exact Concise.ClaudeModel.mul_ne xz (cj_ne xz) bad.symm
  refine ⟨x,y,z,l,r,radii,side,fun s =>
    ⟨tg_data_nondegenerate s x y (nx s) (ny s) d,
      tg_data_nondegenerate s x z (nx s) (nz s) e,gap s⟩,?_⟩
  have between := (tg_data_side b x y x z (nx b) (ny b) (nx b) (nz b)).mp side
  have back : tg_eta b y po = tg_eta b z po := by
    unfold tg_eta
    rw [tg_right b y,tg_right b z,tg_data_diag b y x yy,tg_data_diag b z x zz]
  exact fun orbit => gap b ((tg_gram_orbit_iff b po x y po x z
    (tg_data_no b) (nx b) (ny b) (tg_data_no b) (nx b) (nz b) rfl between back).mpr orbit)

#print axioms tg_data_lagrange
#print axioms tg_data_no
#print axioms tg_data_inv_live
#print axioms tg_data_nondegenerate
#print axioms tg_data_overlap_iff
#print axioms tg_data_distinct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

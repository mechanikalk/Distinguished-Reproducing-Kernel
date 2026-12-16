import ReturnTriangleModel
import ReturnTriangleExample
import ReturnTriangleRadius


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

/-- The comparison with the origin detects exactly the vanishing of
    the recovered two-coordinate Hermitian product. -/
theorem tg_data_zero (x y : Pt B₀) :
    Projective.pairing Concise.ClaudeModel.Q pe x y po ↔ Concise.ClaudeModel.h x y = 𝟘 := by
  constructor
  · intro h
    exact congrArg Prod.fst (pair_unique model_start.1.spine (tg_model_pair x y) h)
  intro h
  have p := tg_model_pair x y
  rw [h] at p
  exact p

/-- On the measurement domain a shared side reading is precisely
    equality of the normalized norms. -/
theorem tg_data_side (s : Bool) (x y u v : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘)
    (c : tg_form s u u ≠ 𝟘) (d : tg_form s v v ≠ 𝟘) :
    tg_side Concise.ClaudeModel.Q pe s x y u v ↔ tg_eta s x y = tg_eta s u v := by
  constructor
  · rintro ⟨t,⟨q,h⟩,⟨r,k⟩⟩
    have l := ((tg_model_metric_iff s x y q t).mp h).2.2.2
    have m := ((tg_model_metric_iff s u v r t).mp k).2.2.2
    exact congrArg Prod.fst (l.symm.trans m)
  intro h
  refine ⟨_,⟨_,tg_model_metric s x y a b⟩,?_⟩
  rw [h]
  exact ⟨_,tg_model_metric s u v c d⟩

theorem tg_data_diag (s : Bool) (x y : Pt B₀)
    (h : Concise.ClaudeModel.h x x = Concise.ClaudeModel.h y y) :
    tg_form s x x = tg_form s y y := by
  cases s <;> dsimp only [tg_form] <;> rw [h]

theorem tg_data_live (x : Pt B₀) (s : Bool)
    (h : ∃ v : B₀, v ≠ 𝟘 ∧ tg_form s x x = v*v†) : tg_form s x x ≠ 𝟘 := by
  obtain ⟨_,n,e⟩ := h
  rw [e]
  exact Concise.ClaudeModel.mul_ne n (cj_ne n)

/-- Convert the orthogonality and form equations to incidence data.
    Both signs have the same radial readings in the two triangles. -/
theorem tg_data_readings (b : Bool) (x y z : Pt B₀)
    (xy : Concise.ClaudeModel.h x y = 𝟘) (xz : Concise.ClaudeModel.h x z ≠ 𝟘)
    (yy : Concise.ClaudeModel.h y y = Concise.ClaudeModel.h x x)
    (zz : Concise.ClaudeModel.h z z = Concise.ClaudeModel.h x x)
    (hx : ∀ s : Bool, ∃ v : B₀, v ≠ 𝟘 ∧ tg_form s x x = v*v†)
    (unit : tg_form b x z * (tg_form b x z)† = 𝟙) :
    Projective.pairing Concise.ClaudeModel.Q pe x y po ∧
      ¬ Projective.pairing Concise.ClaudeModel.Q pe x z po ∧
      (∀ s : Bool, tg_side Concise.ClaudeModel.Q pe s po x po x ∧
        tg_side Concise.ClaudeModel.Q pe s po y po z ∧
        Projective.domain Concise.ClaudeModel.Q pe s x y ∧
        Projective.domain Concise.ClaudeModel.Q pe s x z) ∧
      tg_side Concise.ClaudeModel.Q pe b x y x z := by
  have nx (s) := tg_data_live x s (hx s)
  have ny (s) : tg_form s y y ≠ 𝟘 := by rw [tg_data_diag s y x yy]; exact nx s
  have nz (s) : tg_form s z z ≠ 𝟘 := by rw [tg_data_diag s z x zz]; exact nx s
  refine ⟨(tg_data_zero x y).mpr xy,fun k => xz ((tg_data_zero x z).mp k),?_,?_⟩
  · intro s
    have no : tg_form s (po : Pt B₀) po ≠ 𝟘 := by rw [tg_left]; exact Fld.one_ne_zero
    refine ⟨(tg_data_side s po x po x no (nx s) no (nx s)).mpr rfl,
      (tg_data_side s po y po z no (ny s) no (nz s)).mpr ?_,
      (tg_model_domain s x y).mpr ⟨nx s,ny s⟩,(tg_model_domain s x z).mpr ⟨nx s,nz s⟩⟩
    unfold tg_eta
    rw [tg_left s y,tg_left s z,tg_data_diag s y x yy,tg_data_diag s z x zz]
  apply (tg_data_side b x y x z (nx b) (ny b) (nx b) (nz b)).mpr
  have one : tg_form b x y = 𝟙 := by
    cases b <;> dsimp only [tg_form] <;> rw [xy] <;> fring
  unfold tg_eta
  rw [one,cj1,mul1,unit,tg_data_diag b y x yy,tg_data_diag b z x zz]

/-- The three side readings of either chosen sign, even with both
    radial readings supplied for each sign, need not detect orthogonality. -/
theorem tg_data (i : B₀) (sk : i† = -i) (sq : i*i = -𝟙) (b : Bool) :
    ∃ x y z : Pt B₀, Projective.pairing Concise.ClaudeModel.Q pe x y po ∧
      ¬ Projective.pairing Concise.ClaudeModel.Q pe x z po ∧
      (∀ s : Bool, tg_side Concise.ClaudeModel.Q pe s po x po x ∧
        tg_side Concise.ClaudeModel.Q pe s po y po z ∧
        Projective.domain Concise.ClaudeModel.Q pe s x y ∧
        Projective.domain Concise.ClaudeModel.Q pe s x z) ∧
      tg_side Concise.ClaudeModel.Q pe b x y x z := by
  obtain ⟨x,y,z,xy,xz,yy,zz,hx,unit,_,_⟩ := tg_example i sk sq b
  exact ⟨x,y,z,tg_data_readings b x y z xy xz yy zz hx unit⟩

#print axioms tg_data_zero
#print axioms tg_data_side
#print axioms tg_data_diag
#print axioms tg_data_live
#print axioms tg_data_readings
#print axioms tg_data
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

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
open Concise.FieldModel (model_grid model_plus model_times model_adjoint)

/-- On the coordinate plane, the projective pairing is the Hermitian
    product. The value is recovered by the two incidence grid readings. -/
theorem tg_model_pair (x y : Pt B₀) :
    Projective.pairing Concise.ClaudeModel.Q pe x y (Concise.ClaudeModel.h x y,𝟘) :=
  pair_grid model_start.1.spine (model_grid x.1 x.2) (model_grid y.1 y.2)
    (model_adjoint y.1) (model_adjoint y.2) (model_times x.1 y.1†) (model_times x.2 y.2†)
    (model_plus _ _)

theorem tg_model_plus (a b : B₀) :
    Projective.plus Concise.ClaudeModel.Q pe (a,𝟘) (b,𝟘) (a+b,𝟘) := by
  have p := (model_start (F:=B₀)).1.spine
  exact (p.incidence.projective_plus p.moves _ _ _).mpr (model_plus a b)

theorem tg_model_times (a b : B₀) :
    Projective.times Concise.ClaudeModel.Q pe (a,𝟘) (b,𝟘) (a*b,𝟘) := by
  have p := (model_start (F:=B₀)).1.spine
  exact (p.incidence.projective_times p.moves _ _ _).mpr (model_times a b)

theorem tg_model_minus (a b : B₀) :
    Projective.minus Concise.ClaudeModel.Q pe (a,𝟘) (b,𝟘) (a + -b,𝟘) := by
  have add := tg_model_plus b (a + -b)
  rw [show b + (a + -b) = a by fring] at add
  exact add

theorem tg_model_star (a : B₀) :
    Projective.star Concise.ClaudeModel.Q pe (a,𝟘) (a†,𝟘) := by
  have s := model_start (F:=B₀)
  have p := s.1.spine
  exact (projective_star_iff p).mpr (adjoint_conjugate p s.from_contact (model_adjoint a))

theorem tg_model_inverse {a : B₀} (ha : a ≠ 𝟘) :
    Projective.inverse Concise.ClaudeModel.Q pe (a,𝟘) (Fld.inv a,𝟘) := by
  have mul := tg_model_times a (Fld.inv a)
  rw [mulI ha] at mul
  exact mul

/-- The same incidence pairing gives both signed forms. -/
theorem tg_model_form (s : Bool) (x y : Pt B₀) :
    Projective.form Concise.ClaudeModel.Q pe s x y (tg_form s x y,𝟘) := by
  refine ⟨_,tg_model_pair x y,?_⟩
  cases s with
  | false => exact tg_model_minus 𝟙 (Concise.ClaudeModel.h x y)
  | true => exact tg_model_plus 𝟙 (Concise.ClaudeModel.h x y)

theorem tg_model_denom (s : Bool) (x y : Pt B₀) :
    Projective.denom Concise.ClaudeModel.Q pe s x y (tg_form s x x * tg_form s y y,𝟘) :=
  ⟨_,tg_model_form s x x,_,tg_model_form s y y,tg_model_times _ _⟩

/-- On the non-null domain, the two incidence outputs are exactly the
    complementary projective quadrance and normalized pairing norm. -/
theorem tg_model_metric (s : Bool) (x y : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘) :
    Projective.metric Concise.ClaudeModel.Q pe s x y (𝟙 + -(tg_eta s x y),𝟘) (tg_eta s x y,𝟘) :=
  ⟨_,tg_model_denom s x y,_,tg_model_inverse (Concise.ClaudeModel.mul_ne a b),
    _,tg_model_form s x y,_,tg_model_star _,_,tg_model_times _ _,tg_model_times _ _,
    tg_model_minus _ _⟩

theorem tg_model_form_iff (s : Bool) (x y z : Pt B₀) :
    Projective.form Concise.ClaudeModel.Q pe s x y z ↔ z = (tg_form s x y,𝟘) := by
  obtain ⟨_,_,_,single⟩ := form_value model_start.1.spine s x y
  exact ⟨fun h => (single _ h).trans (single _ (tg_model_form s x y)).symm,
    fun eq => eq.symm ▸ tg_model_form s x y⟩

/-- Precisely the null diagonals are excluded from the metric domain. -/
theorem tg_model_domain (s : Bool) (x y : Pt B₀) :
    Projective.domain Concise.ClaudeModel.Q pe s x y ↔
      tg_form s x x ≠ 𝟘 ∧ tg_form s y y ≠ 𝟘 := by
  have p := (model_start (F:=B₀)).1.spine
  constructor
  · rintro ⟨_,⟨a,xx,b,yy,mul⟩,live⟩
    obtain rfl := (tg_model_form_iff s x x a).mp xx
    obtain rfl := (tg_model_form_iff s y y b).mp yy
    obtain ⟨l,r⟩ := live_factors p mul live
    exact ⟨fun z => l (by rw [z]; exact p.origin),fun z => r (by rw [z]; exact p.origin)⟩
  rintro ⟨a,b⟩
  exact reading_domain p (tg_model_metric s x y a b)

/-- The coordinate formula gives every allowed pair of measurements,
    including a proof that no pair exists at a null diagonal. -/
theorem tg_model_metric_iff (s : Bool) (x y q t : Pt B₀) :
    Projective.metric Concise.ClaudeModel.Q pe s x y q t ↔
      tg_form s x x ≠ 𝟘 ∧ tg_form s y y ≠ 𝟘 ∧
      q = (𝟙 + -(tg_eta s x y),𝟘) ∧ t = (tg_eta s x y,𝟘) := by
  have start := model_start (F:=B₀)
  have p := start.1.spine
  constructor
  · intro h
    have dom := reading_domain p h
    obtain ⟨a,b⟩ := (tg_model_domain s x y).mp dom
    obtain ⟨_,_,_,single⟩ := metric_on_domain p start.from_contact dom
    obtain ⟨u,v⟩ := single _ _ h
    obtain ⟨r,w⟩ := single _ _ (tg_model_metric s x y a b)
    exact ⟨a,b,u.trans r.symm,v.trans w.symm⟩
  rintro ⟨a,b,rfl,rfl⟩
  exact tg_model_metric s x y a b

theorem tg_model_compact_live (x : Pt B₀) : tg_form true x x ≠ 𝟘 := by
  have start := model_start (F:=B₀)
  exact ((tg_model_domain true x x).mp
    (compact_domain start.1.spine start.from_contact x x)).1

theorem tg_model_compact (x y : Pt B₀) :
    Projective.metric Concise.ClaudeModel.Q pe true x y
      (𝟙 + -(tg_eta true x y),𝟘) (tg_eta true x y,𝟘) :=
  tg_model_metric true x y (tg_model_compact_live x) (tg_model_compact_live y)

#print axioms tg_model_pair
#print axioms tg_model_plus
#print axioms tg_model_times
#print axioms tg_model_minus
#print axioms tg_model_star
#print axioms tg_model_inverse
#print axioms tg_model_form
#print axioms tg_model_denom
#print axioms tg_model_metric
#print axioms tg_model_form_iff
#print axioms tg_model_domain
#print axioms tg_model_metric_iff
#print axioms tg_model_compact_live
#print axioms tg_model_compact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

import ReturnCutSelection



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


variable {L A B : X → X → X → Prop} {s s' : Bool}

/-- At every nonzero x the compact diagonal and its opposite reciprocal
    cell determine the two degrees separately. -/
theorem kc_at (test : kc_trial K L e f o) (nx : x≠o)
    (xa : IntrinsicSum (Links K) x a o) :
    let Q := Links K
    ∃ t d z, Projective.form Q e true x x t ∧ K x x d ∧ L a x z ∧
      Times Q e f d z e ∧
      ∀ m n : Nat, (Power Q e f t m d ∧
        ∃ u, Power Q e f t n u ∧ Times Q e f u z e) ↔ (m=3 ∧ n=3) := by
  intro Q
  have du := kc_trial_iff.mp test
  have r := datum_returns_at du.1
  have p := r.spine
  obtain ⟨t,rt,hx,_⟩ := form_value p true x x
  obtain ⟨d,cell⟩ := Escape.table_value r x x
  have nd := (Temperature.diagonal r cell).2.2
  obtain ⟨b,sq,cu⟩ := Range.returned_form r cell hx
  have mul := p.incidence.projective_times p.moves
  have tt := (mul _ _ _).mp sq
  have bt := (mul _ _ _).mp cu
  obtain ⟨z,_,nz,dz,_⟩ := p.two_sided_inverse (product_axis bt) nd
  have out := ((kc_reciprocal r).mp du a x z).mpr
    ⟨x,d,negate_reverse p xa,cell,.inr ((mul _ _ _).mpr dz)⟩
  have cube : Power Q e f t 3 d :=
    ⟨b,⟨t,⟨e,⟨rt,rfl⟩,p.unit_left rt⟩,tt⟩,bt⟩
  have live : ¬ Origin Q x := fun zero => nx (p.pin zero)
  refine ⟨t,d,z,hx,cell,out,dz,?_⟩
  intro m n
  constructor
  · rintro ⟨pow,u,exp,uz⟩
    have eq := p.cancel_right nz uz dz
    subst u
    exact ⟨bn_unique_degree r cell live rt pow cube,bn_unique_degree r cell live rt exp cube⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨cube,d,cube,dz⟩

#print axioms kc_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

import ReturnMacBase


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


open Concise.FieldModel Concise.ClaudeModel Concise.ClaudeModel.Fld

/-- The same listed plane omits the cubic reading and has a fixed
    line exhausted by the intrinsic constructions. Pass from its
    concrete coordinates to the links of its own compact table. -/
theorem mc_first :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (S : Nat → X → Prop),
      cu_history K L e f o S ∧ ¬ cb_target K e ∧ hr_bounded (Links K) e f ∧
      hr_listed X ∧ ge_exhaustive (Links K) e f o := by
  obtain ⟨r,heat,asym⟩ := PolarLift.polar_model_total
  let pts := Euclid.complexListing.prod Euclid.complexListing
  obtain ⟨S,hist⟩ := cu_run r heat asym pts.encode pts.back
  let K := Entries (compactPoint (F:=Euclid.Complex))
  have eq := (ReflectionExamples.model_frame Euclid.Complex).2
  have bound := hr_field Euclid.stable Euclid.bounded eq
  have actual : cx_frame K pe (Links K) pe pf po :=
    ⟨hist.2.1,hist.2.2.1,Eq,bridge_identity _,rfl⟩
  have model : cx_frame K pe (Concise.ClaudeModel.Q : Pt Euclid.Complex → Pt Euclid.Complex → Prop) pe pf po := by
    refine ⟨cb_field_law Euclid.stable Euclid.total,model_start,Eq,
      ⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,?_⟩,rfl⟩
    rintro x y _ _ rfl rfl
    exact (eq x y).symm
  have full := (ge_frame_iff hist.2.2.2.1 model actual).mp ge_first_generated
  refine ⟨_,K,_,_,_,_,S,hist,?_,bound,hr_listing_of pts,full⟩
  obtain ⟨d,add,miss⟩ := cb_omission (cb_complex (cb_series cb_rational))
  rintro ⟨x,y,w,sum,hit⟩
  have p := r.spine
  have sw := (p.incidence.projective_plus p.moves _ _ _).mp sum
  have pin := (Seed.moves p.incidence p.moves).single p.origin sw add
  exact miss x y (pin ▸ hit)

/-- A nonnegative cube root of the doubled unit lies outside the
    generated fixed line. The universal copy cannot cover its target. -/
theorem mc_proper (h : rf_law Q e o) (s : Start Q e f o) (a : ge_exhaustive Q e f o)
    (k : rf_law (Links C) E O) (t : Start (Links C) E F O)
    (j : rf_solution (Links C) E C D')
    (v : ∃ x a d, NormBelow (Links C) E F O x ∧ Times (Links C) E F x x a ∧
      Times (Links C) E F a x d ∧ Plus (Links C) E F E E d) :
    ∃ T, gp_copy Q e C D' E T ∧ ¬ (∀ y, ∃ x, T x y) := by
  obtain ⟨T,copy,test⟩ := gp_into h s a j
  refine ⟨T,copy,?_⟩
  intro onto
  have frame : cx_frame C E (Links C) E F O := ⟨k,t,Eq,bridge_identity _,rfl⟩
  have full := (test _ _ _ _ _ frame).mp onto
  obtain ⟨x,b,d,ox,xx,bx,ee⟩ := v
  exact ge_outside k t xx bx ee (full x (norm_square_fixed t.1.spine (lub_cone t ox)))

#print axioms mc_first
#print axioms mc_proper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

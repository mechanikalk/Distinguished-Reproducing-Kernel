import ObservedNearPatch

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


variable {S T : X → Prop}

local notation "L" => Links K
variable {U V : X → X → Prop}


/-- Read the horizontal component and undo its slide. The
    residual is silent on the first axis, so the two-family test
    either makes it the origin or exhibits a transverse contact. -/
theorem on_split (g : OrbitEquation K e f o) (s : Productive K e f o)
    (ho : Origin L o) (cov : AxisCover K e o) (view : on_sight K e f)
    (ex : Links K e x) : Aligned L e x ∨ ∃ a, Partner K f a ∧ Links K x a := by
  have path : PathEquation K e f o (JointStop K e f o) := g
  obtain ⟨a,p⟩ := contact_addresses path ex x
  have ax := lr_read ho cov p
  have ne : ¬ Origin L e := fun z => z x ex
  have pin {t : X} (h : Origin L t) : t=o :=
    (cov t ⟨t,zero_axis h,fun _ => Iff.rfl⟩).resolve_right (fun t => t.live ne h)
  have pa := (cov a ⟨_,p.1,fun _ => Iff.rfl⟩).resolve_left (by
    intro eq
    have ae := (ax e (.inl rfl)).mp (links_swap ex)
    exact ho e (eq ▸ ae))
  obtain ⟨M,N,m,ea⟩ := pa
  obtain ⟨A,slide,oe⟩ := s.slides
  have sl := via_motion (linked_reverse m).parallel (cm_f_live ho s ex) slide
  have oa : Via (Reverse M) A o a := ⟨o,e,m.fixes ho pin,oe,ea⟩
  obtain ⟨w,wx⟩ := sl.onto x
  have ow := (sl.compare ne oa wx).mpr (flip ax)
  rcases view w with silent|⟨u,pu,wu⟩
  · have wo := pin silent
    subst w
    exact .inl (cm_horizontal ho cov g s (contact_addresses path ex x) (sl.along wx))
  have fu := pu.resolve_left (fun eu => ho u ((total_on_line ow eu.aligned).mpr wu))
  exact .inr ⟨u,fu,(total_on_line (sl.along wx) fu.aligned).mp wu⟩

/-- The tested points have an actual contact on each axis.
    For each, the only parameters sought are two source columns.
    No image of the tested point is named. -/
def on_mixed (K : X → X → X → Prop) (e f : X) :=
  ∀ x, Links K e x → (∃ t, Partner K f t ∧ Links K x t) →
    ∃ a b, Aligned (Links K) a x ∧ on_patch K e f a b

theorem on_near (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (view : on_sight K e f) (test : on_mixed K e f) :
    lg_near K e := by
  intro x ex
  have pop : Seed.Populated K :=
    ex.elim (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩) (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩)
  have s := g.productive.mp pop
  rcases on_split g s ho cov view ex with ax|contact
  · have c : Coupled K Eq := by
      refine ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_⟩
      rintro _ _ _ _ rfl rfl _ _ _
      exact Iff.rfl
    exact ⟨x,Eq,c,rfl,ax⟩
  obtain ⟨a,b,ax,patch⟩ := test x ex contact
  exact on_reaches (on_marks g s ho ex cov view) (on_expand view ex patch) ax

#print axioms on_split
#print axioms on_mixed
#print axioms on_near
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

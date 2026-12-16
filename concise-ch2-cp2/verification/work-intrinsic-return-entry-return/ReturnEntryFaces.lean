import ReturnEntryPolarity
import ReturnEntryPush

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

variable {L : X → X → X → Prop}

/-- Changing the incidence predicate by a pointwise equivalence
does not change any of the normalized values at a fixed reference. -/
theorem ent_eq_kernel (h : cpx_base Q e o M) (h' : cpx_base P e o N)
    (eq : Equivalent Q P) : Agree (ent_kernel Q e) (ent_kernel P e) := by
  have d : Bridge Q P Eq := ⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,
    by rintro x y a b rfl rfl; exact eq x y⟩
  exact fun x y t => ent_push_kernel h h' d rfl rfl rfl rfl

/-- The opposite incidence reindexes the probes by the same intrinsic
negative on every cell. Thus normalized labels agree on both signs
before the cyclic product trial. -/
theorem ent_neg_kernel (g : uc_base Q e o M) :
    Agree (ent_kernel (po_flip Q o) e) (ent_kernel Q e) := by
  have seed := cf_of_base g
  have neg := cf_opposite seed
  have base := (cpx_marked.mpr (oc_backward (cf_plain g))).1
  have opp := (cpx_marked.mpr (oc_backward
    (cf_other g (P:=po_flip Q o) (fun _ _ => Iff.rfl) (cf_sym seed neg)))).1
  intro x y t
  apply and_congr (cf_ray seed neg)
  constructor
  · intro a H J p
    have s := sc_join ((cpx_pairs base).1 H J p) neg.1
    have test := (cf_pairs seed neg).mpr s
    exact (ent_front_probe neg.1).trans ((a _ _ (pmv_of test)).trans (ent_front_probe neg.1).symm)
  intro a H J p
  have m := (cf_pairs seed neg).mp ((cpx_pairs opp).1 H J p)
  have test := sc_join m (rb_shift_back neg.1)
  exact (ent_back_probe neg.1).trans ((a _ _ (pmv_of test)).trans (ent_back_probe neg.1).symm)

/-- The observed incidence of either returned face determines the
very same normalized kernel on the original labels. -/
theorem ent_both (s : rf_solution Q e K L) :
    Agree (ent_kernel (Links K) e) (ent_kernel Q e) ∧
    Agree (ent_kernel (Links L) e) (ent_kernel Q e) := by
  obtain ⟨_,_,_,o,M,D,N,h,d,g,k,l,a,b,_⟩ := oc_again s
  have base := (cpx_marked.mpr h).1
  have plain := (cpx_marked.mpr (oc_backward (cf_plain g.1))).1
  have seed := cf_of_base g.1
  have opp := (cpx_marked.mpr (oc_backward
    (cf_other g.1 (P:=po_flip (ProbeHit Q D) o) (fun _ _ => Iff.rfl)
      (cf_sym seed (cf_opposite seed))))).1
  have pos := ent_eq_kernel plain (cpx_marked.mpr a).1 k
  have flip := ent_eq_kernel opp (cpx_marked.mpr b).1 l
  exact ⟨fun x y t => (pos x y t).symm.trans (ent_twist_kernel base d g.1),
    fun x y t => (flip x y t).symm.trans
      ((ent_neg_kernel g.1 x y t).trans (ent_twist_kernel base d g.1))⟩

/-- The given reference can be kept. Neither equality of functions
nor any new choice of marks is required. -/
theorem ent_faces (h : ent_frame Q e o M) (ok : ent_datum Q) :
    Agree (ent_kernel (Links (Dual Q e true)) e) (ent_kernel Q e) ∧
    Agree (ent_kernel (Links (Dual Q e false)) e) (ent_kernel Q e) :=
  ent_both (ent_equation.mpr ⟨⟨ok,o,M,h⟩,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩)

#print axioms ent_eq_kernel
#print axioms ent_neg_kernel
#print axioms ent_both
#print axioms ent_faces
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

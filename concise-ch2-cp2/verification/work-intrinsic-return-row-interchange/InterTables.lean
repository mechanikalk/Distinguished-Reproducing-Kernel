import InterSelect
import UnitReturn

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

open Concise.ContactInput

theorem ixc_free (w : rw_marked Q e o f M D P) : il_at Q x ↔ ∃ y, Q x y := by
  constructor
  · rintro ⟨_,_,_,_,r⟩
    exact (pmx_contact r.1 (il_step r) r.2.2.2.1).1.imp fun _ h => r.1 _ _ h
  intro h
  obtain ⟨_,_,_,_,_,r⟩ := (un_free w).mpr h
  exact ⟨_,_,_,_,ixc_drop r⟩

/-- Retain an arbitrarily specified starting reference. -/
theorem ixc_pointed : il_at Q x ↔ un_at Q x := by
  constructor
  · intro s
    obtain ⟨_,_,_,_,_,_,w⟩ := ixc_frame (ixc_literal.mpr ⟨x,s⟩)
    exact (un_free (ixc_restore w)).mpr ((ixc_free (ixc_restore w)).mp s)
  rintro ⟨_,_,_,_,_,w⟩
  exact ⟨_,_,_,_,ixc_drop w⟩

theorem ixc_solution : rax_solution Q x K L ↔ transverse Q ∧
    (Q x x ∨ ∃ n u, (∀ t, ¬ Q u t) ∧ shiftBy Q x n u ∧ Q n x) ∧
    Concise.ContactInput.readings Q x K L := by
  apply un_solution.trans
  exact ⟨fun h => ⟨ixc_weaken h.1,h.2⟩,fun h => ⟨ixc_previous.mp h.1,h.2⟩⟩

/-- A contact-preserving interchange is self-adjoint on the recovered
    comparison. Here both arguments are points of the original table. -/
theorem ixc_preserve (w : dc_marked Q e o f M D P)
    (xu : ixc_swap Q e o f x u) (yv : ixc_swap Q e o f y v) :
    ap_value Q e o x y a ↔ ap_value Q e o u v a := by
  obtain ⟨_,h,k⟩ := ixc_compare w xu yv
  exact ⟨fun p => dc_ap_compat w k am_refl am_refl (dc_ap_unique w h p),
    fun p => dc_ap_compat w h am_refl am_refl (dc_ap_unique w k p)⟩

theorem ixc_adjoint (w : dc_marked Q e o f M D P)
    (xu : ixc_swap Q e o f x u) (yv : ixc_swap Q e o f y v) :
    ap_value Q e o u y a ↔ ap_value Q e o x v a :=
  ixc_preserve w (ixc_rev xu) yv

/-- The interchange acts on both inputs. Each output stays at its
    original scalar label, even for the reciprocal at its pole. -/
theorem ixc_invariant (w : dc_marked Q e o f M D P)
    (r : Concise.ContactInput.readings Q e K L)
    (xu : ixc_swap Q e o f x u) (yv : ixc_swap Q e o f y v) :
    (K x y z ↔ K u v z) ∧ (L x y z ↔ L u v z) := by
  obtain ⟨k,l⟩ := (tl_formula (ixc_restore w)).mp r
  constructor
  · apply (k x y z).trans
    refine Iff.trans ?_ (k u v z).symm
    exact ⟨fun ⟨a,h,g⟩ => ⟨a,(ixc_preserve w xu yv).mp h,g⟩,
      fun ⟨a,h,g⟩ => ⟨a,(ixc_preserve w xu yv).mpr h,g⟩⟩
  apply (l x y z).trans
  refine Iff.trans ?_ (l u v z).symm
  exact ⟨fun ⟨a,b,c,h,g⟩ => ⟨a,b,c,(ixc_preserve w xu yv).mp h,g⟩,
    fun ⟨a,b,c,h,g⟩ => ⟨a,b,c,(ixc_preserve w xu yv).mpr h,g⟩⟩

#print axioms ixc_free
#print axioms ixc_pointed
#print axioms ixc_solution
#print axioms ixc_preserve
#print axioms ixc_adjoint
#print axioms ixc_invariant
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

import TransportInput
import TransportClosure
import TransportSum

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

theorem tl_add (w : rw_marked Q e o f M D P) :
    shiftBy Q x y z ↔ IntrinsicSum Q x y z := ts_iff w

theorem tl_chart (w : rw_marked Q e o f M D P) :
    translateAll Q b x u ↔ td_transport Q b x u :=
  ⟨fun p k j d => p k j ((tl_add w).mpr d),fun p k j d => p k j ((tl_add w).mp d)⟩

theorem tl_match : matched Q x k y l ↔ tf_match Q x k y l :=
  ⟨fun p H J m => p H J ⟨rw_pair_literal.mpr m.1,rw_pair_literal.mpr m.2.1,m.2.2⟩,
   fun p H J m => p H J ⟨rw_pair_literal.mp m.1,rw_pair_literal.mp m.2.1,m.2.2⟩⟩

theorem tl_law (w : rw_marked Q e o f M D P) {R₀ : X → X → X → X → Prop} :
    coherent Q n R₀ ↔ th_tests Q n R₀ := by
  constructor
  · rintro ⟨h,s,r,f⟩
    exact ⟨fun _ _ _ _ _ _ _ _ a b c d t => tl_match.mp
      (h _ _ _ _ _ _ _ _ ((tl_chart w).mpr a) b c ((tl_add w).mpr d) (tl_match.mpr t)),
      fun _ _ _ _ _ _ _ a b => s _ _ _ _ _ _ _ ((tl_add w).mpr a) ((tl_chart w).mpr b),
      fun _ _ _ _ _ _ _ a b => r _ _ _ _ _ _ _ ((tl_add w).mpr a) ((tl_chart w).mpr b),
      fun _ _ _ _ _ _ a b => f _ _ _ _ _ _ ((tl_add w).mpr a) ((tl_add w).mpr b)⟩
  rintro ⟨h,s,r,f⟩
  exact ⟨fun _ _ _ _ _ _ _ _ a b c d t => tl_match.mpr
    (h _ _ _ _ _ _ _ _ ((tl_chart w).mp a) b c ((tl_add w).mp d) (tl_match.mp t)),
    fun _ _ _ _ _ _ _ a b => s _ _ _ _ _ _ _ ((tl_add w).mp a) ((tl_chart w).mp b),
    fun _ _ _ _ _ _ _ a b => r _ _ _ _ _ _ _ ((tl_add w).mp a) ((tl_chart w).mp b),
    fun _ _ _ _ _ _ a b => f _ _ _ _ _ _ ((tl_add w).mp a) ((tl_add w).mp b)⟩

theorem tl_defined (w : rw_marked Q e o f M D P) :
    (∃ u, translateAll Q b x u) ↔ ∃ u, td_transport Q b x u :=
  ⟨fun ⟨_,p⟩ => ⟨_,(tl_chart w).mp p⟩,fun ⟨_,p⟩ => ⟨_,(tl_chart w).mpr p⟩⟩

theorem tl_variation (w : rw_marked Q e o f M D P) :
    variation Q b x v d ↔ tf_return Q b x v d := by
  apply Iff.trans _ (th_exact w).symm
  constructor
  · rintro (⟨p,n,R,h,t,r⟩|⟨no,od⟩)
    · exact .inl ⟨(tl_defined w).mp p,n,R,h,(tl_law w).mp t,r⟩
    exact .inr ⟨fun p => no ((tl_defined w).mpr p),od⟩
  rintro (⟨p,n,R,h,t,r⟩|⟨no,od⟩)
  · exact .inl ⟨(tl_defined w).mpr p,n,R,h,(tl_law w).mpr t,r⟩
  exact .inr ⟨fun p => no ((tl_defined w).mp p),od⟩

/-- Read contacts directly from the complement of the range. -/
def tl_missing (A : X → X → X → Prop) (x b : X) := ¬ ∃ u, A b u x

theorem tl_decode (h : rows Q) : Equivalent Q (tl_missing (translateAll Q)) := by
  obtain ⟨_,_,_,_,_,_,w⟩ := rw_literal.mp h
  intro x b
  apply Iff.trans (td_read w x b)
  exact ⟨fun no ⟨u,p⟩ => no ⟨u,(tl_chart w).mp p⟩,
         fun no ⟨u,p⟩ => no ⟨u,(tl_chart w).mpr p⟩⟩

#print axioms tl_add
#print axioms tl_chart
#print axioms tl_match
#print axioms tl_law
#print axioms tl_defined
#print axioms tl_variation
#print axioms tl_missing
#print axioms tl_decode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

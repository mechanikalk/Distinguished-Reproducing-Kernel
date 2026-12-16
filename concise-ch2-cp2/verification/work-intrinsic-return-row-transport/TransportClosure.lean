import TransportReflection
import TransportFaithful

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

variable {R₀ : X → X → X → X → Prop}

theorem th_blank (w : rw_marked Q e o f M D P) (ox : Origin Q x)
    (law : th_tests Q o R₀) (r : R₀ b x v d) : SameRow Q d v := by
  obtain ⟨h,hh⟩ := tr_half w b
  have base : td_transport Q h x x := fun k j _ =>
    ⟨fun hit => (ox k hit).elim,fun hit => (ox j hit).elim⟩
  obtain ⟨z,p,t⟩ := law.2.1 _ _ _ _ _ _ _ hh base r
  obtain ⟨a,ha,_⟩ := (an_group w).inverse h
  have xx := (ag_rows w am_refl am_refl ((am_is_zero w).mp ox)).mp
    ((an_group w).reversible.zero ox x).2
  exact law.2.2.1 _ _ _ _ _ _ _ ha base p (law.2.2.2 _ _ _ _ _ _ ha xx t)

theorem th_include (w : rw_marked Q e o f M D P) (xu : td_transport Q b x u)
    (law : th_tests Q o R₀) (r : R₀ b x v d) : tf_return Q b x v d := by
  obtain ⟨z,fz⟩ := tc_total w b x v
  have dz : SameRow Q d z := by
    rcases ag_classify w x with ox|⟨k,xk⟩
    · exact am_trans (th_blank w ox law r) (am_rev (((tc_regular w xu).mp fz).1 ox))
    exact th_live w (fun t => t _ xk) xu law r fz
  exact (tc_regular w xu).mpr (tf_shift dz ((tc_regular w xu).mp fz))

theorem th_supply (w : rw_marked Q e o f M D P) : th_tests Q o (tf_return Q) :=
  ⟨fun _ _ _ _ _ _ _ _ xu r xk kb => (((tc_regular w xu).mp r).2 _ _ _ xk kb).mpr,
   fun _ _ _ _ _ _ _ bc xu => (tc_compose w bc xu).mp,
   fun _ _ _ _ _ _ _ bc xu p q => (tc_roundtrip w bc xu).mp ⟨_,p,q⟩,
   fun _ _ _ _ _ _ bc xt => (tr_reverse w bc xt).mp⟩

theorem th_origin (w : rw_marked Q e o f M D P) (on' : Origin Q n) (p : th_tests Q n R₀) :
    th_tests Q o R₀ := by
  have zero {i j} (s : IntrinsicSum Q i j o) : IntrinsicSum Q i j n :=
    (ag_rows w am_refl am_refl ((am_is_zero w).mp on')).mpr s
  exact ⟨p.1,p.2.1,fun _ _ _ _ _ _ _ bc => p.2.2.1 _ _ _ _ _ _ _ (zero bc),
    fun _ _ _ _ _ _ bc xt => p.2.2.2 _ _ _ _ _ _ (zero bc) (zero xt)⟩

theorem th_exact (w : rw_marked Q e o f M D P) :
    tf_return Q b x v d ↔
      ((∃ u, td_transport Q b x u) ∧
        ∃ n R₀, Origin Q n ∧ th_tests Q n R₀ ∧ R₀ b x v d) ∨
      ((¬ ∃ u, td_transport Q b x u) ∧ Origin Q d) := by
  constructor
  · intro p
    rcases p with ⟨u,xu,r⟩|pole
    · exact .inl ⟨⟨u,xu⟩,o,tf_return Q,ra_origin w,th_supply w,.inl ⟨u,xu,r⟩⟩
    exact .inr pole
  rintro (⟨⟨u,xu⟩,n,R,hn,h,r⟩|pole)
  · exact th_include w xu (th_origin w hn h) r
  exact .inr pole

#print axioms th_blank
#print axioms th_include
#print axioms th_supply
#print axioms th_origin
#print axioms th_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

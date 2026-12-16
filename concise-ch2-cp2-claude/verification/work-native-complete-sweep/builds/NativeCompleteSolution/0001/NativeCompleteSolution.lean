import NativeCompleteFixed

/-! The orbit-selected fixed point and the arithmetic decoded from either single projection graph. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}

theorem projection_decoder (g : DualTests Q e f o) (v : ProjectionTable Q e f o K) :
    ShearDecoder K Q e f o ∧ Agree (TableReturn K) K ∧
    Agree (GraphKernel K true) (Renew Q e f o) ∧
    Agree (GraphKernel K false) (ReverseValue Q e (Renew Q e f o)) := by
  have p := g.1.geometry.spine
  have a := g.1.geometry.anchor
  have read := (projection_table p a ((dilation_abelian p a).mp g.2)).mp v
  have prior := (spread_bootstrap (measured_iff.mpr g)).readings K read
  have old := (spread_reconstruct (measured_iff.mpr g)).both
  have new := (renew_exact g).both
  exact ⟨prior.1,prior.2.1,
    fun x y z => (prior.2.2.1 x y z).trans ((old.2.1 x y z).trans (new.2.1 x y z).symm),
    fun x y z => (prior.2.2.2 x y z).trans ((old.2.2 x y z).trans (new.2.2 x y z).symm)⟩

theorem echo_unique (d : DualTests Q e f o) (k : EchoFixed K e i j)
    (eq : Equivalent Q (KernelEdges K)) : o=j ∧ Agree K (Renew Q e f o) :=
  renew_unique d k.datum eq

theorem echo_exists :
    (∃ K, EchoFixed K e f o ∧ Equivalent Q (KernelEdges K)) ↔ DualTests Q e f o := by
  refine ⟨fun ⟨_,k,t⟩ => move_tests k.tests t.reverse,fun d => ?_⟩
  exact ⟨_,echo_iff.mpr (renew_datum d),(renew_exact d).both.1⟩

theorem echo_same (g : EchoFixed K e f o) (k : EchoFixed L e i j)
    (eq : Equivalent (KernelEdges K) (KernelEdges L)) : o=j ∧ Agree K L := by
  obtain ⟨w,h⟩ := echo_unique g.tests k eq
  exact ⟨w,fun x y z => (g.renew x y z).trans (h x y z).symm⟩

theorem echo_selection (g : DualTests Q e f o) (m : SuccessorPoint Q e j)
    (two : Plus Q e f e e h) :
    let T := AtIndex Q e f o j
    EchoFixed (Echo T e f o) e f o ∧ Agree (Echo T e f o) (Renew Q e f o) ∧
    (Agree T (Echo T e f o) ↔ Plus Q e f h e j) := by
  have d := at_index g m
  obtain ⟨_,w,eq⟩ := echo_once d
  exact ⟨w,fun x y z => (d.echo x y z).trans (reapply_renew d x y z),
    eq.trans (degree_selection d two m (fun _ _ _ => Iff.rfl))⟩

theorem echo_decode (g : EchoFixed K e f o) :
    let Q := KernelEdges K
    ShearArithmetic Q e f ∧
    ShearDecoder (Returned Q e f o) Q e f o ∧
    ShearDecoder (Residual Q e f o) Q e f o ∧
    ∀ L, ProjectionTable Q e f o L → Agree K (GraphKernel L true) ∧
      Agree (ReverseValue Q e (Renew Q e f o)) (GraphKernel L false) := by
  have d := g.tests
  have m := measured_iff.mpr d
  refine ⟨m.arithmetic,(projection_decoder d (.inl (fun _ _ _ => Iff.rfl))).1,
    (projection_decoder d (.inr (fun _ _ _ => Iff.rfl))).1,?_⟩
  intro L l
  obtain ⟨_,_,r,s⟩ := projection_decoder d l
  exact ⟨fun x y z => (g.renew x y z).trans (r x y z).symm,fun x y z => (s x y z).symm⟩

#print axioms projection_decoder
#print axioms echo_unique
#print axioms echo_exists
#print axioms echo_same
#print axioms echo_selection
#print axioms echo_decode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

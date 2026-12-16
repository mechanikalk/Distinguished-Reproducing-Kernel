import NativeAxialSelectionSplit

/-! The commutator of two self-adjoint scalars is skew. Commuting fixed scalars with skew scalars therefore tests centrality without choosing a phase. -/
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
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


def MixedCommute (Q : X → X → Prop) (e f o : X) :=
  ∀ {a x y}, Adjoint Q e f a a → Adjoint Q e f x y → Plus Q e f x y o → CommutesAt Q e f a x

theorem mixed_fixed (p : Spine Q e f o) (k : MixedCommute Q e f o)
    (hu : Adjoint Q e f u u) (hv : Adjoint Q e f v v) : CommutesAt Q e f u v := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨a,uv⟩ := p.product hu.1 hv.1
  obtain ⟨b,vu⟩ := p.product hv.1 hu.1
  have ab := hu.product p hv uv vu
  obtain ⟨_,s⟩ := ops.sum_exists p.origin ab.radial ab.1
  obtain ⟨_,double⟩ := ops.sum_exists p.origin ab.radial ab.radial
  obtain ⟨w,_,adj,zero,rest⟩ := skew_split p ab s double
  rcases p.split adj.radial with hw|nw
  · obtain rfl := p.pin hw
    have eq := ops.cancel p.origin (add_chain p s (ops.plus_zero ab.1 p.origin) rest) double
    exact ⟨a,uv,eq ▸ vu⟩
  obtain ⟨_,uw,wu⟩ := k hu adj zero
  obtain ⟨_,un⟩ := p.product hu.1 adj.1
  have skew := p.left_dist zero uw un (p.times_zero_right hu.1)
  have next := k hv (adj.product p hu wu un) skew
  obtain ⟨_,r,l⟩ := commute_factor p nw wu (k hv adj zero) next
  exact ⟨_,l,r⟩

theorem mixed_centre (p : Spine Q e f o) (k : MixedCommute Q e f o)
    (hu : Adjoint Q e f u u) : ScalarCentre Q e f u := by
  intro x z ux
  have ops := Seed.moves p.incidence p.moves
  have rx := (product_axes ux).2
  obtain ⟨_,a⟩ := adjoint_exists p rx
  obtain ⟨_,s⟩ := ops.sum_exists p.origin rx a.1
  obtain ⟨_,double⟩ := ops.sum_exists p.origin rx rx
  obtain ⟨_,_,bd,b0,zb⟩ := skew_split p a s double
  have fixed := mixed_fixed p k hu (a.add p (a.reverse p) s (ops.commute p.origin s))
  obtain ⟨_,ux',xu⟩ := skew_halve p hu.1 double (skew_sum p zb fixed (k hu bd b0))
  exact p.incidence.rays.single ux' ux ▸ xu

theorem mixed_norms (p : Spine Q e f o) (k : MixedCommute Q e f o) : NormsCentral Q e f :=
  fun adj sq _ m => mixed_centre p k (adj.product p (adj.reverse p) sq sq) m

#print axioms MixedCommute
#print axioms mixed_fixed
#print axioms mixed_centre
#print axioms mixed_norms
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

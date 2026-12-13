import NativePolarReturnChoice
import NativePolarReturnConstruct

/-! Comparing two return rules on a single input. Any active axial input forces agreement of the outputs, even if only one relation is a symmetry. -/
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

variable (p : Spine Q e f o)
include p

theorem response_unique (d : PolarReturn Q e o D) (k : RespondsAt Q e o N)
    (rx : Radial Q e x) (dx : D x y) (nx : N x z) (ax : ¬ Origin Q x) :
    z=y := by
  have ry := d.axial p rx dx
  obtain ⟨b,neg⟩ := (half_turn p).1.total e
  have nb : ¬ Origin Q b :=
    fun h => p.unit (((negate_bridge p).origin ((half_iff p e b).mp neg)).mpr h)
  obtain ⟨_,rt,ty,_⟩ := p.divide_right ry (fun w => ax ((d.1.origin dx).mpr w)) (half_axis p neg)
  have nt := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr ty) nb).1
  obtain ⟨_,m,mo,mt⟩ := p.normalize rt nt
  have my := p.parallel_at m mo mt ty
  obtain ⟨w,mz⟩ := m.total z
  have eq := half_single p ((k m mo mt nx mz).mp ((d.2 m mo mt dx my).mpr neg)) neg
  subst w
  have rz := p.parallel_axis (parallel_reverse m) mo (half_axis p neg) mz
  exact p.axis_unique rz ry ((m.compare p.unit mz my).mpr ident)

theorem PolarReturn.adjoint (d : PolarReturn Q e o D) (c : ContactUnit Q e) :
    MirrorsAxis Q e f D := by
  intro x y rx dx
  rcases p.split rx with z|n
  · obtain rfl := p.pin z
    obtain rfl := p.pin ((d.1.origin dx).mp p.origin)
    exact adjoint_zero p
  obtain ⟨_,u⟩ := twin_total p x
  exact response_unique p d (twin_contact p c) rx dx u n ▸ u.axis p rx

theorem PolarReturn.flipped (d : PolarReturn Q e o D) (c : Q e e) :
    MirrorsAxis Q e f (Chain D (fun x y => IntrinsicSum Q x y o)) := by
  rintro x z rx ⟨y,dx,neg⟩
  rcases p.split rx with hz|n
  · have hy := (d.1.origin dx).mp hz
    have h := ((negate_bridge p).origin neg).mp hy
    exact (p.pin h).symm ▸ (p.pin hz).symm ▸ adjoint_zero p
  obtain ⟨u,twin⟩ := twin_total p x
  obtain ⟨v,op⟩ := (negate_bridge p).left u
  have eq := response_unique p d (twin_loop p c) rx dx (z:=v) ⟨_,twin,op⟩ n
  subst v
  have adj := twin.axis p rx
  have single := p.axis adj.1 ((negate_square p z u).mp
    ⟨y,negate_reverse p neg,negate_reverse p op⟩)
  exact single.symm ▸ adj

#print axioms response_unique
#print axioms PolarReturn.adjoint
#print axioms PolarReturn.flipped
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

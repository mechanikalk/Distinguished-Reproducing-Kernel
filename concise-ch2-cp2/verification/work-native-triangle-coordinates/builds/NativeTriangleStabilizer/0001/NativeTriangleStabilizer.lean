import NativeTriangleSelection
import NativeTriangleCommute
import NativeTriangleFixed
import NativeTriangleRange

/-! The full table determines both carriers by fixed points. One mark selects the coefficients and two marks select the scalar ray. -/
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

variable {M N D : X → X → Prop}


def FixedAt (A : X → X → X → Prop) (e i x : X) :=
  ∀ D, Transport A D → D e e → D i i → ∀ y, D x y → y=x

theorem fixed_axis (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (frame : TriangleFrame A Q e o i) (x : X) : FixedAt A e i x ↔ Radial Q e x := by
  have p := h.spine
  constructor
  · intro fixed
    obtain ⟨d,de⟩ := solo_mirror h vA
    have g := p.row_zero frame.2.1
    have z := (Seed.moves p.incidence p.moves).plus_zero (zero_axis p.origin) p.origin
    have mi : Mirror Q e f i i := ⟨_,_,_,g,⟨_,p.origin,z⟩,g⟩
    obtain ⟨_,dx⟩ := d.1 x
    obtain rfl := fixed _ d de mi _ dx
    obtain ⟨_,_,_,r,opp,k⟩ := dx
    obtain rfl := p.height r k (fun _ => Iff.rfl)
    obtain rfl := p.pin (p.double_zero opp)
    exact (p.aligned_axis _).mp ⟨_,r.1,p.labels (p.row_zero r.1) r⟩
  intro rx D d de di y dx
  obtain ⟨_,k⟩ := (graph_local h vA).1 x i
  have r : ResolvesRay A Q e o i := ((frame_resolves h vA).mp frame).2.2.2
  exact (r rx (push_radial p (reading_bridge h vA d) de dx rx)
    ⟨marks_orbit h vA ⟨_,d,de,dx⟩,_,k,(d.2.2 dx di _).mp k⟩).symm

theorem fixed_coefficient (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (c : Abelian Q e f) (x : X) : FixedAt A e e x ↔ Adjoint Q e f x x :=
  Iff.trans ⟨fun g D d u => g D d u u,fun g D d u _ => g D d u⟩
    ((solo_stabilizer h vA c x).symm.trans (solo_iff h vA c x))

theorem fixed_labels (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (c : Abelian Q e f) (l : A x y a) : FixedAt A e e a :=
  (fixed_coefficient h vA c a).mpr (label_fixed h vA (fun _ _ _ j => c j) l)

theorem triangle_rigid (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A) :
    TriangleFrame A Q e o i ↔ RigidFrame Q e i := by
  refine (frame_iff h vA).trans ?_
  exact ⟨fun g => (rigid_frame_iff h).mpr ⟨abelian_invariance h g.1,
    (phase_image_iff h.spine h.anchor).mpr g.2⟩,rigid_frame h⟩

#print axioms FixedAt
#print axioms fixed_axis
#print axioms fixed_coefficient
#print axioms fixed_labels
#print axioms triangle_rigid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

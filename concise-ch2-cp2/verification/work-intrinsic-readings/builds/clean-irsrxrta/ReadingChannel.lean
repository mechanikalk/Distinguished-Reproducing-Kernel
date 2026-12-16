import ProbeEntry
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

namespace Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow (Ball End Later Positive)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- The ordered product in ScaledOffset recovers the half-trace from
   two labels. Neither an imaginary mark nor commutative multiplication
   enters the reading or its verification. -/
def Reading (A : X → X → X → Prop) (x a : X) :=
  ∃ e o k t r, TableOne A e ∧ TableCentre A o ∧ Radial (Mutual A) e x ∧
    ReadPlus A k k e ∧ FromLabel A e o o x t ∧ FromLabel A e o x e r ∧
    ScaledOffset A k t r a

theorem reading_iff (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A) :
    Reading A x a ↔ HalfTrace Q e f x a := by
  have p := h.spine
  obtain ⟨k,half⟩ := bisect_scalar p (x:=e) (.inl rfl)
  obtain ⟨_,t,m0,_⟩ := h.arithmetic.values o x
  obtain ⟨_,r,m1,_⟩ := h.arithmetic.values x e
  have visible := (mutually_presented h g).radial e x
  have encode {b} (tr : HalfTrace Q e f x b) :
      Radial Q e x ∧ ¬ Origin Q t ∧ ScaledOffset A k t r b := by
    have rb := (tr.fixed p).1
    obtain ⟨_,_,ax,_,_⟩ := id tr
    obtain ⟨_,xu⟩ := p.product ax.radial ax.1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,add⟩ := (h.arithmetic.compact _ _ _ _).mp m0
    obtain ⟨_,mul⟩ := p.product rb add.1
    obtain ⟨nt,sum,_⟩ := ordered_formula h ax xu tr m0 m1 half mul
    exact ⟨ax.radial,nt,_,(read_times h g _ _ _).mpr mul,(read_plus h g _ _ _).mpr sum⟩
  constructor
  · rintro ⟨_,_,_,_,_,one,zero,rad,d,u,v,offset⟩
    obtain rfl := (table_one h g _).mp one
    obtain rfl := (centre_iff h g _).mp zero
    obtain rfl := bisect_unique p ((read_plus h g _ _ _).mp d) half
    obtain rfl := (from_label h g m0 _).mp u
    obtain rfl := (from_label h g m1 _).mp v
    obtain ⟨_,tr⟩ := trace_exists p (visible.mpr rad)
    obtain ⟨_,nt,val⟩ := encode tr
    exact offset_unique h g nt val offset ▸ tr
  intro tr
  obtain ⟨rx,_,val⟩ := encode tr
  exact ⟨e,o,k,t,r,(table_one h g _).mpr rfl,(centre_iff h g _).mpr rfl,
    visible.mp rx,(read_plus h g _ _ _).mpr half,(from_label h g m0 _).mpr rfl,
    (from_label h g m1 _).mpr rfl,val⟩

#print axioms Reading
#print axioms reading_iff

end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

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
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- Adjoint preserves the squared norm, so a single finiteness bound
   suffices for the two terms of the trace. -/
theorem adjoint_finite (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (fx : Continuity.Finite Q e f x) (ax : Adjoint Q e f x y) :
    Continuity.Finite Q e f y := by
  obtain ⟨t,pt,n,b,⟨z,cx,zx⟩,rep,add⟩ := fx
  obtain rfl := conjugate_unique h.spine h.anchor cx (adjoint_conjugate h.spine h.anchor ax)
  exact ⟨t,pt,n,b,⟨x,adjoint_conjugate h.spine h.anchor (ax.reverse h.spine),ab zx⟩,rep,add⟩

theorem ratio_finite (m₀ : Mobile Q e f i) (pa : Positive Q e a) :
    Continuity.Finite Q e f a := by
  have ca := sr_fixed m₀ (.inr (.inl pa))
  obtain ⟨_,ops,r,s⟩ := m₀.panel.toPanel
  obtain ⟨_,sq⟩ := ops.product_exists r s ca.1 ca.1
  exact ⟨_,pos_mul m₀ pa pa sq,bound_exact m₀ ⟨_,ca,sq⟩⟩

theorem half_product (p : Spine Q e f o) (half : Plus Q e f b b e)
    (dbl : Plus Q e f a a t) : Times Q e f b t a := by
  obtain ⟨_,mul⟩ := p.product ((p.incidence.projective_plus p.moves _ _ _).mpr half).1 dbl.1
  have eq := bisect_unique p (p.right_dist half mul mul (p.unit_left dbl.1)) dbl
  exact eq ▸ mul

/- The product and sum limits bound all allowed pairs. Each trace
   sample is among them, even for a graph with missing indices. -/
theorem trace_end (h : FactorGeometry Q e f o) (ab : Abelian Q e f) (m₀ : Mobile Q e f i)
    (endU : Flow.End Q e U x) (fx : Continuity.Finite Q e f x) (tr : HalfTrace Q e f x a) :
    Flow.End Q e (fun n u => ∃ v, U n v ∧ HalfTrace Q e f v u) a := by
  obtain ⟨y,t,ax,sum,dbl⟩ := tr
  obtain ⟨b,pb,half⟩ := pos_half m₀ (pos_unit m₀)
  let self : NativeIncidenceDiagram.Relabel Q Q :=
    ⟨id, fun eq => eq, fun x => ⟨x,rfl⟩, fun _ _ => Iff.rfl⟩
  have ey := star_end m₀ self rfl endU (adjoint_conjugate h.spine h.anchor ax)
  have et := add_end m₀ endU ey sum
  have ft := finite_add m₀ fx (adjoint_finite h ab fx ax) sum
  have eb : Flow.End Q e (fun _ u => u=b) b :=
    fun _ _ => ⟨e,m₀.panel.mark_unit,fun _ _ _ _ eq => .inl eq⟩
  have ea := mul_end m₀ eb et (ratio_finite m₀ pb) ft (half_product h.spine half dbl)
  intro r pr
  apply tail_map (at_end ea pr)
  rintro _ _ tail u ⟨v,uv,w,s,av,add,twice⟩
  exact tail u ⟨b,s,rfl,⟨v,w,uv,⟨v,uv,adjoint_conjugate h.spine h.anchor av⟩,add⟩,
    half_product h.spine half twice⟩

#print axioms adjoint_finite
#print axioms ratio_finite
#print axioms half_product
#print axioms trace_end

end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State


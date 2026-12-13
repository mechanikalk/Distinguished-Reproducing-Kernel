import NativeAntipodeDecoder

/-! Identify the observed channel from its diagonal. Return through either recovered projection without supplying the channel as a mark. -/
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

def TableQuadrance (A : X → X → X → Prop) :=
  ReadAntipode A (fun P b => quadrance P b true)

def TableSpread (A : X → X → X → Prop) :=
  ReadAntipode A (fun P b => spread P b true)

def TableReturn (A : X → X → X → Prop) (x y z : X) :=
  ∃ a, A x x a ∧ ((TableCentre A a ∧ TableQuadrance A x y z) ∨
    (TableOne A a ∧ TableSpread A x y z))

variable (h : FactorGeometry Q e f o) (hv : RowGraph Q e f o A)
include h hv

theorem projection_return : Agree (TableReturn A) A := by
  have d := antipode_decoder h hv
  have ne : e≠o := fun eq => h.spine.unit (eq.symm ▸ h.spine.origin)
  intro x y z
  have u := measurement_values (A:=A) h (endpoint_diagonal h x)
  rcases hv with v|v
  · constructor
    · rintro ⟨a,l,⟨_,q⟩|⟨b,_⟩⟩
      · exact (v x y z).mpr ((d.quadrance x y z).mp q)
      exact (ne (((d.unit a).mp b).symm.trans ((u.1 v a).mp l))).elim
    exact fun k => ⟨o,(u.1 v _).mpr rfl,.inl ⟨(d.zero _).mpr rfl,
      (d.quadrance x y z).mpr ((v x y z).mp k)⟩⟩
  constructor
  · rintro ⟨a,l,⟨b,_⟩|⟨_,t⟩⟩
    · exact (ne (((u.2 v a).mp l).symm.trans ((d.zero a).mp b))).elim
    exact (v x y z).mpr ((d.spread x y z).mp t)
  exact fun k => ⟨e,(u.2 v _).mpr rfl,.inr ⟨(d.unit _).mpr rfl,
    (d.spread x y z).mpr ((v x y z).mp k)⟩⟩

theorem projection_fold :
    ∀ B, Agree B (TableQuadrance A) ∨ Agree B (TableSpread A) →
      AntipodeArithmetic B Q e f o ∧ Agree (TableReturn B) B ∧
      Agree (TableQuadrance B) (TableQuadrance A) ∧ Agree (TableSpread B) (TableSpread A) := by
  intro B val
  have d := antipode_decoder h hv
  have k : RowGraph Q e f o B := val.imp
    (fun t x y z => (t x y z).trans (d.quadrance x y z))
    (fun t x y z => (t x y z).trans (d.spread x y z))
  have b := antipode_decoder h k
  exact ⟨b,projection_return h k,
    fun x y z => (b.quadrance x y z).trans (d.quadrance x y z).symm,
    fun x y z => (b.spread x y z).trans (d.spread x y z).symm⟩

#print axioms TableQuadrance
#print axioms TableSpread
#print axioms TableReturn
#print axioms projection_return
#print axioms projection_fold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

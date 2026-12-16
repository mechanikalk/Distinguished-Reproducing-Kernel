import NativePencilDecode

/-! Totality, unique values and two-sided inversion expressed solely on the unmarked measurement graph. -/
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
variable {G F H : (X → X → Prop) → Prop}

def DrawUnique (L : X → X → X → Prop) (T : X → Prop) :=
  ∃ z, DrawValues L z ∧ T z ∧ ∀ t, T t → t=z

def DrawTotal (L : X → X → X → Prop) :=
  (∀ x y, DrawValues L x → DrawValues L y →
    DrawUnique L (DrawRead L DrawAdd x y) ∧ DrawUnique L (DrawRead L DrawSubtract x y) ∧
    DrawUnique L (DrawRead L DrawMultiply x y)) ∧
  (∀ x y, DrawValues L x → DrawMark L y → DrawUnique L (DrawRead L DrawIterate x y)) ∧
  ∀ x, DrawValues L x → ¬ TableCentre L x →
    ∃ y, DrawValues L y ∧ ¬ TableCentre L y ∧ DrawReciprocal L x y ∧ DrawReciprocal L y x ∧
      ∀ z, DrawReciprocal L x z ∨ DrawReciprocal L z x → z=y

theorem draw_unique (m : MatchesDrawings Q e f o L) {T B : X → Prop}
    (eq : ∀ t, T t ↔ B t) (k : AxisValue Q e B) : DrawUnique L T := by
  obtain ⟨z,r,h,u⟩ := k
  exact ⟨z,(m.axis z).mpr r,(eq z).mpr h,fun t l => u t ((eq t).mp l)⟩

theorem draw_total (d : DualTests Q e f o) (v : PencilMeasure Q e f o L) : DrawTotal L := by
  have m := matches_drawings d v
  have ar := (measured_iff.mpr d).arithmetic
  have g := pencil_detect d v
  have p := d.1.geometry.spine
  refine ⟨?_,?_,?_⟩
  · intro x y rx ry
    obtain ⟨a,s,t⟩ := ar.values ((m.axis x).mp rx) ((m.axis y).mp ry)
    exact ⟨draw_unique m (m.add x y) a,draw_unique m (m.sub x y) s,draw_unique m (m.mul x y) t⟩
  · intro x y rx ry
    exact draw_unique m (m.power x y) (ar.iterate ((m.axis x).mp rx) ((m.mark y).mp ry))
  intro x rx nx
  have n : ¬ Origin Q x := fun h => nx ((g.zero x).mpr (p.pin h))
  obtain ⟨y,ry,ny,l,r,k⟩ := ar.reciprocals ((m.axis x).mp rx) n
  have live : ¬ TableCentre L y := fun h => ny (((g.zero y).mp h).symm ▸ p.origin)
  exact ⟨y,(m.axis y).mpr ry,live,(m.inverse x y).mpr l,(m.inverse y x).mpr r,
    fun z h => k z (h.imp (m.inverse x z).mp (m.inverse z x).mp)⟩

#print axioms DrawUnique
#print axioms DrawTotal
#print axioms draw_unique
#print axioms draw_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

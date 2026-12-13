import NativeTriangleFormula

/-! Read two coefficients from the graph. Its diagonal identifies the projection. The only operations used on the three off-diagonal labels come from the graph itself. -/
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


def ReadPlus (A : X → X → X → Prop) := ReadAntipode A Projective.plus

def ReadTimes (A : X → X → X → Prop) := ReadAntipode A Projective.times

def FromLabel (A : X → X → X → Prop) (e o x y t : X) :=
  (A o o e ∧ A x y t) ∨ (A o o o ∧ ∃ q, A x y q ∧ ReadPlus A t q e)

def ScaledOffset (A : X → X → X → Prop) (k t w a : X) :=
  ∃ u, ReadTimes A a t u ∧ ReadPlus A k u w

def TableCoordinates (A : X → X → X → Prop) (i x a b : X) :=
  ∃ e o k t r s, TableOne A e ∧ TableCentre A o ∧ Radial (Mutual A) e x ∧
    ReadPlus A k k e ∧ FromLabel A e o o x t ∧ FromLabel A e o x e r ∧
    FromLabel A e o x i s ∧ ScaledOffset A k t r a ∧ ScaledOffset A k t s b

variable (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
include h vA

theorem read_plus : Agree (ReadPlus A) (Plus Q e f) := by
  intro x y z
  have p := h.spine
  have d := detected_exact h vA
  refine (raw_read h vA Projective.plus (Plus Q e f) (d.plus e) ?_ x y z)
  exact fun x y z => (p.incidence.projective_plus p.moves x y z).symm

theorem read_times : Agree (ReadTimes A) (Times Q e f) :=
  fun x y z => ((antipode_decoder h vA).times x y z).trans (h.arithmetic.times x y z)

theorem from_label (m : RowMeasure Q e f o x y q t) (r : X) :
    FromLabel A e o x y r ↔ r=t := by
  have p := h.spine
  have opp : e≠o := fun d => p.unit (d.symm ▸ p.origin)
  have test := measurement_values (A:=A) h (endpoint_diagonal h o)
  have val := measurement_values (A:=A) h m
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,add⟩ := (h.arithmetic.compact _ _ _ _).mp m
  have sum := (p.incidence.projective_plus p.moves _ _ _).mp add
  have ops := Seed.moves p.incidence p.moves
  have op := read_plus h vA
  rcases vA with v|v
  · constructor
    · rintro (⟨g,_⟩|⟨_,_,l,s⟩)
      · exact (opp ((test.1 v _).mp g)).elim
      obtain rfl := (val.1 v _).mp l
      exact ops.cancel p.origin (ops.commute p.origin ((op _ _ _).mp s)) (ops.commute p.origin sum)
    rintro rfl
    exact .inr ⟨(test.1 v _).mpr rfl,_,(val.1 v _).mpr rfl,(op _ _ _).mpr sum⟩
  exact ⟨fun k => k.elim (fun g => (val.2 v _).mp g.2)
    (fun g => (opp ((test.2 v _).mp g.1).symm).elim),
    fun d => .inl ⟨(test.2 v _).mpr rfl,(val.2 v _).mpr d⟩⟩

theorem offset_unique (nt : ¬ Origin Q t) (u : ScaledOffset A k t w a)
    (v : ScaledOffset A k t w b) : a=b := by
  obtain ⟨_,ar,au⟩ := u
  obtain ⟨_,br,bu⟩ := v
  have p := h.spine
  obtain rfl := (Seed.moves p.incidence p.moves).cancel p.origin
    ((read_plus h vA _ _ _).mp au) ((read_plus h vA _ _ _).mp bu)
  exact p.cancel_right nt ((read_times h vA _ _ _).mp ar) ((read_times h vA _ _ _).mp br)

#print axioms ReadPlus
#print axioms ReadTimes
#print axioms FromLabel
#print axioms ScaledOffset
#print axioms TableCoordinates
#print axioms read_plus
#print axioms read_times
#print axioms from_label
#print axioms offset_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

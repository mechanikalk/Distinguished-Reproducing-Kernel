import NativeRechartGeometry

/-! Reverse the column shift before reading each row factor. The same balance yields the other sign exactly on its nonsingular domain. -/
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

def OppositeFactor (Q : X → X → Prop) (e f o x y a : X) :=
  ∃ v, PointShift Q o y v o ∧ RowFactor Q e f o x v a

def OppositeMeasure (Q : X → X → Prop) (e f o : X) :=
  PointBalance Q e o (OppositeFactor Q e f o)

variable (h : ChartSample Q e f o)
include h

theorem opposite_factor (x y a : X) :
    OppositeFactor Q e f o x y a ↔ Projective.form Q e false x y a := by
  have p := h.spine
  constructor
  · rintro ⟨v,t,r⟩
    obtain ⟨_,_,k,_⟩ := form_value p false x y
    exact other_shift p ((point_shift p _ _ _).mp t) k
      ((row_factor p h.anchor _ _ _).mp r) ▸ k
  intro k
  obtain ⟨v,t⟩ := (sum_laws p).reversible.onto y o
  obtain ⟨_,_,r,_⟩ := form_value p true x v
  exact ⟨v,(point_shift p _ _ _).mpr t,(row_factor p h.anchor _ _ _).mpr (other_shift p t k r ▸ r)⟩

theorem opposite_measure (x y q t : X) :
    OppositeMeasure Q e f o x y q t ↔ Projective.metric Q e false x y q t := by
  have axis {a b c} (r : OppositeFactor Q e f o a b c) : Radial Q e c := by
    obtain ⟨_,_,g⟩ := r
    exact factor_axis h.spine h.anchor g
  exact (point_balance h.spine axis (opposite_factor h) _ _ _ _).trans
    (read_gram h.spine h.anchor (fun _ _ _ => Iff.rfl) _ _ _ _)

theorem opposite_values (x y : X) :
    (∃ q t, OppositeMeasure Q e f o x y q t) ↔ FreePair Q x y :=
  (exists_congr fun _ => exists_congr fun _ => opposite_measure h _ _ _ _).trans
    ((projection_domains h.spine h.anchor false x y).1.trans
      (signed_domains h.spine h.anchor x y).2)

theorem opposite_unique (r : OppositeMeasure Q e f o x y q t)
    (s : OppositeMeasure Q e f o x y a b) : q=a ∧ t=b := by
  obtain ⟨_,_,_,u,v⟩ := (signed_domains h.spine h.anchor x y).2.mpr
    ((opposite_values h x y).mp ⟨_,_,r⟩)
  have l := (opposite_measure h _ _ _ _).mp r
  have k := (opposite_measure h _ _ _ _).mp s
  exact ⟨((u _).mp ⟨_,l⟩).trans ((u _).mp ⟨_,k⟩).symm,
    ((v _).mp ⟨_,l⟩).trans ((v _).mp ⟨_,k⟩).symm⟩

#print axioms OppositeFactor
#print axioms OppositeMeasure
#print axioms opposite_factor
#print axioms opposite_measure
#print axioms opposite_values
#print axioms opposite_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

import NativeTotalValues

/-! Either measurement gives the same multiplication and reciprocal as the paired motions. Both readings, the operation tables and the rule itself return. -/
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

theorem orbit_multiply (d : Datum K e f o) (v : OrbitMeasure K L) :
    Agree (OrbitProduct K) (DrawRead L DrawMultiply) := by
  have g := links_tests d
  have u := (orbit_measure_at d).mp v
  have h := (matches_drawings g u).mul
  have r := (measured_iff.mpr g).arithmetic
  intro x y z
  exact (orbit_product_at d x y z).trans ((axis_product g.1.geometry.spine (datum_axis_orbit d) x y z).trans
    ((h x y z).trans (r.times x y z)).symm)

theorem orbit_reciprocal (d : Datum K e f o) (v : OrbitMeasure K L) (x y : X) :
    OrbitInverse K x y ↔ DrawReciprocal L x y := by
  have j := draw_identities (links_tests d) ((orbit_measure_at d).mp v)
  exact (orbit_inverse_at d x y).trans ((total_inverse_product d x y).trans
    ((orbit_product_at d x y e).symm.trans ((orbit_multiply d v x y e).trans
      (j.2.2.2.2.2.1 x y).symm)))

def OrbitOutput (K : X → X → X → Prop) :=
  (∀ x y, ∃ s q, OrbitSpread K x y s ∧ OrbitQuadrance K x y q) ∧
  ∀ L, OrbitMeasure K L → Equivalent (Detected L) (Links K) ∧
    Agree (Reconstruction L) K ∧ WholeComparison (Reconstruction L) ∧ TableDrawings L ∧
    Agree (OrbitProduct K) (DrawRead L DrawMultiply) ∧
    (∀ x y, OrbitInverse K x y ↔ DrawReciprocal L x y) ∧
    ∀ x y, DrawUnique L (OrbitSpread K x y) ∧ DrawUnique L (OrbitQuadrance K x y) ∧
      ∀ s q, OrbitSpread K x y s → OrbitQuadrance K x y q →
        ∃ e, TableOne L e ∧ DrawRead L DrawAdd s q e

theorem WholeComparison.arithmetic (m : WholeComparison K) : OrbitOutput K := by
  obtain ⟨e,f,o,w,r⟩ := m.trial
  have d := (m.returns w r).datum
  have S := orbit_spread_at d
  have R := orbit_quadrance_at d
  have draw := m.reflects.draw (datum_window d)
  constructor
  · intro x y
    obtain ⟨⟨s,_,hs,_⟩,q,_,hq,_⟩ := draw.1 x y
    exact ⟨s,q,(S x y s).mpr hs,(R x y q).mpr hq⟩
  intro L v
  have u := (orbit_measure_at d).mp v
  obtain ⟨links,rebuild,laws,marks,_,sum⟩ := draw.2 L u
  refine ⟨links,rebuild,m.congr (fun a b c => (rebuild a b c).symm),laws,
    orbit_multiply d v,orbit_reciprocal d v,?_⟩
  intro x y
  have g := matches_drawings (links_tests d) u
  refine ⟨draw_unique g (S x y) (draw.1 x y).1,draw_unique g (R x y) (draw.1 x y).2,?_⟩
  exact fun s q hs hq => ⟨e,(marks.2.1 e).mpr rfl,sum x y s q ((S x y s).mp hs) ((R x y q).mp hq)⟩

theorem orbit_table_unique (m : WholeComparison K) (n : WholeComparison L) {T : X → X → X → Prop}
    (u : OrbitMeasure K T) (v : OrbitMeasure L T) : Agree K L :=
  fun x y z => ((m.arithmetic.2 T u).2.1 x y z).symm.trans ((n.arithmetic.2 T v).2.1 x y z)

theorem ReturnsAt.recovered (m : ReturnsAt K e f o) (r : FullReply K L) :
    OrbitOutput L :=
  ((datum_full m.datum).fold r).1.arithmetic

#print axioms orbit_multiply
#print axioms orbit_reciprocal
#print axioms OrbitOutput
#print axioms WholeComparison.arithmetic
#print axioms orbit_table_unique
#print axioms ReturnsAt.recovered
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

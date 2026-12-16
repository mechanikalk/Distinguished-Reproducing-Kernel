import HistoryReturn


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release Temperature

open NativeIncidencePlane (Power Numeral)
variable {i j : Nat} {h k l : X}

variable {S T : X → Prop} {q g i' j' : X} {n : Nat}

/-- Compare two rows using only five entries of the ternary relation.
    The witnesses can change direction while keeping each diagonal fixed. -/
def Precedes (K : X → X → X → Prop) (x y : X) : Prop :=
  ∃ a b u v, K x x a ∧ K y y b ∧ K u u a ∧ K v v b ∧ K u v a

theorem copy_entry (law : ReturnsAt K e f o) (entry : K x y d)
    (xy : Projective.pairing (Links K) e x y a) (uv : Projective.pairing (Links K) e u v a) :
    K u v d := by
  obtain ⟨p,_,_,ag⟩ := geometry law
  obtain ⟨h,⟨n,pair,sum⟩,cube⟩ := (ag _ _ _).mp entry
  obtain rfl := pair_unique p xy pair
  exact (ag _ _ _).mpr ⟨h,⟨_,uv,sum⟩,cube⟩

/-- Realize the difference of two squared radii by the second coordinate.
    The cross entry is then exactly the smaller diagonal. -/
theorem realize (law : ReturnsAt K e f o) (xx : Projective.pairing (Links K) e x x a)
    (yy : Projective.pairing (Links K) e y y b) (le : NormBelow (Links K) e f a b) :
    Precedes K x y := by
  obtain ⟨p,anc,_,_⟩ := geometry law
  obtain ⟨u,c,uc,prod⟩ := diagonal_square p anc xx
  obtain ⟨d,⟨v,h,vh,mul⟩,sum⟩ := le
  obtain ⟨w,grid⟩ := p.incidence.make p.moves uc.radial vh.radial
  have uu := line_pair p uc.radial uc prod
  have ww := pair_grid p grid grid uc vh prod mul sum
  have uw := pair_grid p (p.row_zero uc.radial) grid uc vh prod (p.times_zero_left vh.1)
    ((Seed.moves p.incidence p.moves).plus_zero (product_axis prod) p.origin)
  obtain ⟨r,_,kx,_⟩ := Release.rises law x
  obtain ⟨s,_,ky,_⟩ := Release.rises law y
  exact ⟨r,s,u,w,kx,ky,copy_entry law kx xx uu,copy_entry law ky yy ww,copy_entry law kx xx uw⟩

theorem paired_output (law : ReturnsAt K e f o) (row : K x y z) :
    Radial (Links K) e z := by
  obtain ⟨p,anc,ab,ag⟩ := geometry law
  obtain ⟨v,rv,_,only⟩ := Polar.dual_value p anc ab true x y
  exact (only z ((ag _ _ _).mp row)).symm ▸ rv

theorem pair_square (p : Spine Q e f o) (sx : SquareValue Q e f x)
    (sq : Times Q e f x x u) : Projective.pairing Q e x x u :=
  line_pair p (norm_square_fixed p sx).1 (norm_square_fixed p sx) sq

#print axioms Precedes
#print axioms copy_entry
#print axioms realize
#print axioms paired_output
#print axioms pair_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range

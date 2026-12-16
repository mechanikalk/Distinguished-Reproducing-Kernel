import RangeAxis
import RangeCube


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

/-- The strict shell test excludes the diagonal itself as a scale
    for every point other than the origin. -/
theorem strict_bound (law : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x)
    (kx : K x x a) (hj : 1 ≤ j) (dec : Decays K e f i j)
    (resp : Temperature.Response K e f x i j w) (mw : Times (Links K) e f m w u)
    (eu : NormBelow (Links K) e f e u) : NormLess (Links K) e a m := by
  obtain ⟨p,anc,_⟩ := Release.geometry law
  have ea := (Temperature.diagonal law kx).2.1
  have ne : e ≠ a := fun eq => nx ((ball_compact_unit law kx).mp eq.symm)
  exact History.interior law kx ⟨(norm_test p anc _ _).mpr ea,ne⟩ hj
    ((sharp law).mp dec) resp mw eu

/-- If a<m and b≤m in the norm cone, then ab≤am<m² when m is live. -/
theorem strict_products (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sa : SquareValue Q e f a) (sm : SquareValue Q e f m) (nm : ¬ Origin Q m)
    (am : NormLess Q e a m) (bm : NormBelow Q e f b m)
    (prod : Times Q e f a b u) (sq : Times Q e f m m v) : NormLess Q e u v := by
  obtain ⟨t,at'⟩ := p.product (product_axes prod).1 (product_axes sq).1
  have cent : NormsCentral Q e f := unit_central ab
  have ut := norm_mul p cent sa prod at' bm
  have tv := norm_mul p cent sm (ab at') sq ((norm_test p anc _ _).mp am.1)
  have ne : t ≠ v := fun eq => am.2 (PencilMoves.cancel_factor p.incidence.rays nm
    (eq ▸ ab at') sq)
  exact norm_strict_right p anc ut ⟨(norm_test p anc _ _).mpr tv,ne⟩

/-- A successful reading forces its own scale into the positive cone. -/
theorem scale_positive (law : ReturnsAt K e f o) (hj : 1 ≤ j)
    (resp : Temperature.Response K e f x i j w) (mw : Times (Links K) e f m w u)
    (eu : NormBelow (Links K) e f e u) : SquareValue (Links K) e f m ∧ ¬ Origin (Links K) m := by
  obtain ⟨p,anc,ab,_⟩ := Release.geometry law
  have nu := Temperature.above_unit p eu
  obtain ⟨_,s,add⟩ := eu
  have su := square_sum p anc (unit_square p) s add
  exact ⟨square_remove p (unit_central ab) resp.1 (responsive law hj resp) (ab mw) su,
    Temperature.live_right p (ab mw) nu⟩

#print axioms strict_bound
#print axioms strict_products
#print axioms scale_positive

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range

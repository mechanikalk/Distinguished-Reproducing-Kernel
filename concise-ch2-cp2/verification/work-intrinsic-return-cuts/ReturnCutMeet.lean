import ReturnFibreProgress


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- The choice c(a+b) = ab+t puts both c and its partner d = t/c
    below each of a and b. No comparison between a and b is needed. -/
theorem ct_meet (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sa : SquareValue Q e f a) (sb : SquareValue Q e f b)
    (st : SquareValue Q e f t) (nt : ¬ Origin Q t)
    (ta : NormBelow Q e f t a) (ae : NormBelow Q e f a e)
    (tb : NormBelow Q e f t b) (be : NormBelow Q e f b e)
    (aa : Times Q e f a a u) (bb : Times Q e f b b v)
    (tu : NormBelow Q e f t u) (tv : NormBelow Q e f t v) :
    ∃ c d, Times Q e f c d t ∧ SquareValue Q e f c ∧ NormBelow Q e f t c ∧
      NormBelow Q e f c e ∧ NormBelow Q e f c a ∧ NormBelow Q e f d a ∧
      NormBelow Q e f c b ∧ NormBelow Q e f d b := by
  have op := Seed.moves p.incidence p.moves
  have cen : NormsCentral Q e f := unit_central ab
  have ra := (product_axes aa).1
  have rb := (product_axes bb).1
  have rt := (norm_square_fixed p st).1
  obtain ⟨_,sx,tx⟩ := ta
  obtain ⟨_,sy,ty⟩ := tb
  have na := norm_sum_live p st sx nt tx
  have nb := norm_sum_live p st sy nt ty
  obtain ⟨h,sum⟩ := op.sum_exists p.origin ra rb
  have sh := square_sum p anc sa sb sum
  have nh := norm_sum_live p sa sb na sum
  obtain ⟨k,mul⟩ := p.product ra rb
  have sk := square_product p cen sa sb mul
  obtain ⟨l,kt⟩ := op.sum_exists p.origin (product_axis mul) rt
  have sl := square_sum p anc sk st kt
  have nl := norm_sum_live p sk st (p.product_nonzero na nb mul) kt
  obtain ⟨c,rc,ch,_⟩ := p.divide_right sum.1 nh kt.1
  have sc := square_remove p cen sh nh (ab ch) sl
  have nc := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr ch) nl).1
  obtain ⟨d,_,dc,_⟩ := p.divide_right rc nc rt
  obtain ⟨_,ah⟩ := p.product ra sum.1
  obtain ⟨_,bh⟩ := p.product rb sum.1
  have ca := (norm_mul_iff p cen sh nh (ab ch) (ab ah)).mp
    ((norm_add_iff p kt (op.commute p.origin (p.left_dist sum aa mul ah))).mpr tu)
  have cb := (norm_mul_iff p cen sh nh (ab ch) (ab bh)).mp
    ((norm_add_iff p kt (p.left_dist sum (ab mul) bb bh)).mpr tv)
  obtain ⟨_,ac⟩ := p.product ra rc
  obtain ⟨_,bc⟩ := p.product rb rc
  have both := p.right_dist sum ac bc (ab ch)
  have da := (norm_mul_iff p cen sc nc (ab dc) (ab ac)).mp
    ((fr_reverse p kt (op.commute p.origin both)).mpr (norm_mul p cen sb bc (ab mul) ca))
  have db := (norm_mul_iff p cen sc nc (ab dc) (ab bc)).mp
    ((fr_reverse p kt both).mpr (norm_mul p cen sa ac mul cb))
  exact ⟨c,d,ab dc,sc,norm_mul p cen sc (ab dc) (p.unit_right rc) (norm_trans p anc da ae),
    norm_trans p anc cb be,ca,da,cb,db⟩

#print axioms ct_meet
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

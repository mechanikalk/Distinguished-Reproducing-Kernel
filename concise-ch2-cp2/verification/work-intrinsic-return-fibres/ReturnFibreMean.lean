import ReturnCalSolution
import ReturnCalModels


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

variable {s : X}

/-- If b = h+t and h = c+t then h² = bc+t². -/
theorem fr_difference (p : Spine Q e f o) (ab : Abelian Q e f)
    (bc : Times Q e f b c a) (ht : Plus Q e f h t b) (ct : Plus Q e f c t h)
    (hh : Times Q e f h h x) (tt : Times Q e f t t y) :
    Plus Q e f a y x := by
  have op := Seed.moves p.incidence p.moves
  have rt := (product_axes tt).1
  obtain ⟨_,bt⟩ := p.product ht.1 rt
  obtain ⟨_,bh⟩ := p.product ht.1 ct.1
  obtain ⟨_,th⟩ := p.product rt ct.1
  have left := p.left_dist ct bc bt bh
  have top := p.right_dist (op.commute p.origin ht) tt (ab th) bt
  have bot := p.right_dist ht hh th bh
  obtain ⟨_,sum⟩ := op.sum_exists p.origin (product_axis bc) (product_axis tt)
  obtain ⟨_,plus⟩ := op.sum_exists p.origin sum.1 (product_axis th)
  have eq := p.plus_assoc sum top plus left
  have out := op.cancel p.origin (op.commute p.origin (eq ▸ plus)) (op.commute p.origin bot)
  exact out ▸ sum

/-- Both means are nonzero and square-valued, with the original product. -/
theorem fr_means (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sb : SquareValue Q e f b) (sc : SquareValue Q e f c)
    (nb : ¬ Origin Q b) (nc : ¬ Origin Q c)
    (bc : Times Q e f b c a) (bd : Plus Q e f b c d)
    (dbl : Plus Q e f h h d) :
    SquareValue Q e f h ∧ ¬ Origin Q h ∧
      ∃ k, SquareValue Q e f k ∧ ¬ Origin Q k ∧ Times Q e f h k a := by
  have op := Seed.moves p.incidence p.moves
  have cen : NormsCentral Q e f := unit_central ab
  have rh := ((p.incidence.projective_plus p.moves _ _ _).mpr dbl).1
  have re : Radial Q e e := .inl rfl
  obtain ⟨two,ee⟩ := op.sum_exists p.origin re re
  have st := square_sum p anc (unit_square p) (unit_square p) ee
  have nt := norm_sum_live p (unit_square p) (unit_square p) p.unit ee
  obtain ⟨_,ht⟩ := p.product rh ee.1
  obtain rfl := op.single p.origin (p.left_dist ee (p.unit_right rh) (p.unit_right rh) ht) dbl
  have sh := square_remove p cen st nt (ab ht) (square_sum p anc sb sc bd)
  have mul := p.incidence.projective_times p.moves
  have nh := (live_factors p ((mul _ _ _).mpr ht) (norm_sum_live p sb sc nb bd)).1
  obtain ⟨k,_,kh,_⟩ := p.divide_right rh nh (product_axis bc)
  have nk := (live_factors p ((mul _ _ _).mpr kh) (p.product_nonzero nb nc bc)).1
  exact ⟨sh,nh,k,square_remove p cen sh nh (ab kh) (square_product p cen sb sc bc),nk,ab kh⟩

/-- Replacing two unequal factors by their arithmetic and harmonic
    means preserves the product and strictly lowers the sum. -/
theorem fr_better (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sb : SquareValue Q e f b) (sc : SquareValue Q e f c)
    (nb : ¬ Origin Q b) (nc : ¬ Origin Q c)
    (bc : Times Q e f b c a) (bd : Plus Q e f b c d) (ne : b≠c) :
    ∃ h k j, SquareValue Q e f h ∧ SquareValue Q e f k ∧ Times Q e f h k a ∧
      Plus Q e f h k j ∧ NormBelow Q e f j d ∧ j≠d ∧ Plus Q e f h h d := by
  have op := Seed.moves p.incidence p.moves
  have fc := norm_square_fixed p sc
  obtain ⟨h,t,ht,ct⟩ := nr_midpoint p (product_axes bc).1 fc.1
  have dbl := nr_mid_sum p ht ct bd
  obtain ⟨sh,nh,k,sk,_,hk⟩ := fr_means p anc ab sb sc nb nc bc bd dbl
  have fh := norm_square_fixed p sh
  have rt := ((p.incidence.projective_plus p.moves _ _ _).mpr ht).2.1
  obtain ⟨u,adj⟩ := adjoint_exists p rt
  obtain ⟨v,sum⟩ := op.sum_exists p.origin fc.1 adj.1
  have av := adjoint_unique p (fc.add p adj ct sum) fh
  subst v
  have au := op.cancel p.origin sum ct
  subst u
  have nt : ¬ Origin Q t := fun z =>
    ne (((norm_equal p ht).mpr z).symm.trans ((norm_equal p ct).mpr z).symm)
  obtain ⟨x,hh⟩ := p.product fh.1 fh.1
  obtain ⟨y,tt⟩ := p.product rt rt
  have gap := fr_difference p ab bc ht ct hh tt
  have ax : NormBelow Q e f a x := ⟨y,⟨t,t,adj,tt⟩,gap⟩
  have kh := (norm_mul_iff p (unit_central ab) sh nh hk hh).mp ax
  obtain ⟨j,hj⟩ := op.sum_exists p.origin fh.1 (product_axes hk).2
  refine ⟨h,k,j,sh,sk,hk,hj,(norm_add_iff p hj dbl).mpr kh,?_,dbl⟩
  intro eq
  have same := op.cancel p.origin (eq ▸ hj) dbl
  exact (norm_strict p gap).mpr (p.product_nonzero nt nt tt)
    (p.incidence.rays.single (same ▸ hk) hh)

#print axioms fr_difference
#print axioms fr_means
#print axioms fr_better
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

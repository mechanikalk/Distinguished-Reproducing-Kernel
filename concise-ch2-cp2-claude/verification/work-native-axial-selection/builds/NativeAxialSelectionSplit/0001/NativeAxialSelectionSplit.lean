import NativeAxialSelectionTrace
import NativeAxialSelectionEquilateral

/-! A central phase takes fixed scalars to skew scalars. Splitting twice a scalar into its trace and its skew part then tests centrality against the skew scalars alone. -/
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


variable (p : Spine Q e f o)
include p

theorem skew_sum (s : Plus Q e f x y z)
    (ax : CommutesAt Q e f t x) (ay : CommutesAt Q e f t y) : CommutesAt Q e f t z := by
  obtain ⟨_,tx,xt⟩ := ax
  obtain ⟨_,ty,yt⟩ := ay
  have rt := (product_axes tx).1
  obtain ⟨_,tz⟩ := p.product rt s.1
  obtain ⟨_,zt⟩ := p.product s.1 rt
  exact ⟨_,tz,p.incidence.single p.moves (p.right_dist s xt yt zt)
    (p.left_dist s tx ty tz) ▸ zt⟩

theorem skew_split (a : Adjoint Q e f x y) (s : Plus Q e f x y z)
    (double : Plus Q e f x x w) :
    ∃ b d, Adjoint Q e f b d ∧ Plus Q e f b d o ∧ Plus Q e f z b w := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨b,yb⟩ := ops.solve p.origin a.1 a.radial
  have rb := ((p.incidence.projective_plus p.moves _ _ _).mpr yb).2.1
  obtain ⟨d,bd⟩ := adjoint_exists p rb
  obtain ⟨_,xd⟩ := ops.sum_exists p.origin a.radial bd.1
  obtain rfl := adjoint_unique p a ((a.reverse p).add p bd yb xd)
  obtain ⟨_,sum⟩ := ops.sum_exists p.origin rb bd.1
  have b0 := ops.cancel p.origin (add_chain p yb sum xd) (ops.plus_zero a.1 p.origin)
  obtain ⟨_,zb⟩ := ops.sum_exists p.origin s.1 rb
  exact ⟨b,d,bd,b0 ▸ sum,p.plus_assoc s yb zb double ▸ zb⟩

theorem skew_halve (rt : Radial Q e t) (s : Plus Q e f x x z)
    (k : CommutesAt Q e f t z) : CommutesAt Q e f t x := by
  have ops := Seed.moves p.incidence p.moves
  have rx := ((p.incidence.projective_plus p.moves _ _ _).mpr s).1
  obtain ⟨a,two⟩ := ops.sum_exists p.origin (a:=e) (b:=e) (.inl rfl) (.inl rfl)
  have live : ¬ Origin Q a := fun h => p.not_two ⟨_,h,two⟩
  obtain ⟨_,ax⟩ := p.product two.1 rx
  have eq := ops.single p.origin (p.right_dist two (p.unit_left rx) (p.unit_left rx) ax) s
  have unit : CommutesAt Q e f t e := ⟨_,p.unit_right rt,p.unit_left rt⟩
  exact commute_factor p live (eq ▸ ax) (skew_sum p two unit unit) k

variable (rt : Radial Q e t)
    (k : ∀ {x y}, Adjoint Q e f x y → Plus Q e f x y o → CommutesAt Q e f t x)
    (q : AxialPhase Q e f o i) (c : ScalarCentre Q e f i)
include rt k q c

theorem skew_fixed (a : Adjoint Q e f x x) : CommutesAt Q e f t x := by
  obtain ⟨j,ij,m,n⟩ := q
  have ni := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr m) p.unit).1
  obtain ⟨_,ix⟩ := p.product ij.radial a.radial
  obtain ⟨_,xj⟩ := p.product a.radial ij.1
  have skew := p.left_dist n (c ix) xj (p.times_zero_right a.radial)
  exact commute_factor p ni ix (c.at_point p ij.radial rt) (k (ij.product p a ix xj) skew)

theorem skew_total : ScalarCentre Q e f t := by
  intro x z tx
  have rx := (product_axes tx).2
  obtain ⟨_,a⟩ := adjoint_exists p rx
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,s⟩ := ops.sum_exists p.origin rx a.1
  obtain ⟨_,double⟩ := ops.sum_exists p.origin rx rx
  obtain ⟨_,_,bd,b0,zb⟩ := skew_split p a s double
  have fixed := skew_fixed p rt k q c (a.add p (a.reverse p) s (ops.commute p.origin s))
  obtain ⟨_,tx',xt⟩ := skew_halve p rt double (skew_sum p zb fixed (k bd b0))
  exact p.incidence.rays.single tx' tx ▸ xt

#print axioms skew_sum
#print axioms skew_split
#print axioms skew_halve
#print axioms skew_fixed
#print axioms skew_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

import RHDivision

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- A count witnesses the gap from x to the upper bound n. -/
def Within (Q : X → X → Prop) (e o x n : X) : Prop :=
  ∃ v, rc_count Q e o v ∧ IntrinsicSum Q x v n

/-- A signed count with magnitude at most n. -/
def Box (Q : X → X → Prop) (e o x n : X) : Prop :=
  ∃ a, rc_count Q e o a ∧ Within Q e o a n ∧ (SameRow Q x a ∨ IntrinsicSum Q a x o)

/-- The two coordinates can be searched independently in the same box. -/
def Grid (Q : X → X → Prop) (e o i z n : X) : Prop :=
  ∃ x y u, Box Q e o x n ∧ Box Q e o y n ∧ am_mul Q e o i y u ∧ IntrinsicSum Q x u z

theorem within_trans (w : rw_marked Q e o f M D P) (ab : Within Q e o a b)
    (bc : Within Q e o b c) : Within Q e o a c := by
  obtain ⟨x,hx,ax⟩ := ab
  obtain ⟨y,hy,by'⟩ := bc
  obtain ⟨z,xy⟩ := (an_group w).reversible.toProbeSum.total x y
  exact ⟨z,count_add w hx hy xy,az_rotate w ax xy by'⟩

/-- For a nonzero count a, the gap to its square is its predecessor times a. -/
theorem count_square_bound (w : rw_marked Q e o f M D P) (ha : rc_count Q e o a)
    (aa : am_mul Q e o a a n) : Within Q e o a n := by
  rcases rc_cases ha with ao|⟨b,hb,ba⟩
  · have no := (am_zero w aa).mpr (.inl ao)
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans ao (am_rev no))⟩
  obtain ⟨v,bv,_⟩ := am_total w (am_star_axis w (rc_self w hb)) a
  exact ⟨v,count_mul w hb ha bv,an_swap w (ad_right w (an_group w) ba bv am_one_left aa)⟩

theorem square_box (w : rw_marked Q e o f M D P) (hx : Whole Q e o x)
    (xx : am_mul Q e o x x n) (le : Within Q e o n m) : Box Q e o x m := by
  rcases hx with h|⟨a,ha,ax⟩
  · exact ⟨x,h,within_trans w (count_square_bound w h xx) le,.inl am_refl⟩
  have ra := am_star_axis w (rc_self w ha)
  obtain ⟨p,aa,_⟩ := am_total w ra a
  obtain ⟨q,aq,_⟩ := am_total w ra x
  have pq := ag_distrib w ax aa aq (am_zero_right w ra)
  have qn := ad_right w (an_group w) ax aq xx am_zero_left
  have pn := an_unique w (an_swap w pq) qn
  have sq := am_move w aa am_refl am_refl pn
  exact ⟨a,ha,within_trans w (count_square_bound w ha sq) le,.inr ax⟩

/-- A norm bound controls both signed coordinates by an internal count. -/
theorem grid_bound (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hz : Gaussian Q e o i z) (zn : NormAt Q e o z n) (le : Within Q e o n m) :
    Grid Q e o i z m := by
  obtain ⟨x,y,u,hx,hy,iy,xu⟩ := hz
  obtain ⟨a,xx,_⟩ := am_total w (am_star_axis w (whole_real w hx)) x
  obtain ⟨b,yy,_⟩ := am_total w (am_star_axis w (whole_real w hy)) y
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  have cn := norm_unique w (norm_squares w hi hx hy iy xu xx yy ab).1 zn
  have sum := (ag_rows w am_refl am_refl cn).mp ab
  have an' : Within Q e o a n := ⟨b,whole_square w hy yy,sum⟩
  have bn : Within Q e o b n := ⟨a,whole_square w hx xx,an_swap w sum⟩
  exact ⟨x,y,u,square_box w hx xx (within_trans w an' le),
    square_box w hy yy (within_trans w bn le),iy,xu⟩

#print axioms within_trans
#print axioms count_square_bound
#print axioms square_box
#print axioms grid_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

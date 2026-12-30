import RHChartAction
import RHMovingLift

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- For the negative face a positive lift cannot land at infinity. -/
theorem ball_lift_live (w : rw_marked Q e o f M D P)
    (form : hs_pair Q e o false a x a x d) (pd : ro_positive Q e o d) :
    ¬ SameRow Q a o := by
  intro z
  obtain ⟨_,_,_,_,_,ac,xx,neg,total⟩ := form
  have eq := (rc_add_zero w ((am_zero w ac).mpr (.inl z))).mp (an_swap w total)
  have neg' := (ag_rows w am_refl eq am_refl).mp neg
  exact pd.2 (ro_proper w (ro_diag w xx) pd.1 neg').2

theorem ball_lift_total (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o false R) (all : hs_defined Q e R)
    (bx : rball Q e o x) : ∃ u, ChartPart Q e o R x u := by
  obtain ⟨d,xx⟩ := hs_total w false am_unit am_unit x x
  obtain ⟨U,h⟩ := all (e,x) am_unit
  exact (lift_iff w law all h).mpr (ball_lift_live w ((law h h d).mp xx) ((hs_ball w xx).mp bx))

/-- Diagonal entries differ by the squared magnitude of the factor. -/
theorem lift_diagonal (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (hit : ChartLift Q e o R x y i)
    (xx : hs_pair Q e o sign e x e x a) (yy : hs_pair Q e o sign e y e y b)
    (ni : NormAt Q e o i n) : am_mul Q e o n b a := by
  obtain ⟨_,U,h,s,t⟩ := hit
  obtain ⟨j,ij,prod⟩ := ni
  obtain ⟨_,nb,_⟩ := am_total w (am_closed w prod (am_star_axis w (am_star_rev w ij))) b
  exact am_move w nb am_refl am_refl
    (hs_unique w (hs_norm w yy ij s t prod nb) ((law h h a).mp xx))

theorem ball_lift_iff (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o false R) (hit : ChartLift Q e o R x y i) :
    rball Q e o x ↔ rball Q e o y := by
  obtain ⟨a,xx⟩ := hs_total w false am_unit am_unit x x
  obtain ⟨b,yy⟩ := hs_total w false am_unit am_unit y y
  obtain ⟨n,ni⟩ := scalar_norm w (chart_factor_axis w hit)
  have nb := lift_diagonal w law hit xx yy ni
  have nn := fun z => hit.1 ((norm_zero w ni).mp z)
  obtain ⟨_,ij,prod⟩ := ni
  have pn : ro_positive Q e o n := ⟨rr_norm w ij prod,nn⟩
  refine (hs_ball w xx).trans (Iff.trans ⟨?_,fun p => ro_times w pn p nb⟩ (hs_ball w yy).symm)
  intro pa
  exact ⟨ro_quot w pn.1 pa.1 pn.2 (aq_comm w nb (hs_axis w yy)),
    fun z => pa.2 ((am_zero w nb).mpr (.inr z))⟩

/-- Positive representatives are one orbit. The negative sign has no
    affine chart loss on this orbit, even away from the stabilizer. -/
theorem signed_orbit (w : rw_marked Q e o f M D P) (x y : X) :
    (∃ R, hs_defined Q e R ∧ hs_preserves Q e o true R ∧ ChartPart Q e o R x y) ∧
    (rball Q e o x → (rball Q e o y ↔
      ∃ R, hs_defined Q e R ∧ hs_preserves Q e o false R ∧ ChartPart Q e o R x y)) := by
  obtain ⟨_,xx⟩ := hs_total w true am_unit am_unit x x
  obtain ⟨_,yy⟩ := hs_total w true am_unit am_unit y y
  obtain ⟨R,i,h,g,hit⟩ := moving_between w xx (compact_positive w xx) yy (compact_positive w yy)
  refine ⟨⟨R,h,g,i,hit⟩,?_⟩
  intro bx
  constructor
  · intro by'
    obtain ⟨_,xm⟩ := hs_total w false am_unit am_unit x x
    obtain ⟨_,ym⟩ := hs_total w false am_unit am_unit y y
    obtain ⟨S,j,s,t,u⟩ := moving_between w xm ((hs_ball w xm).mp bx) ym ((hs_ball w ym).mp by')
    exact ⟨S,s,t,j,u⟩
  rintro ⟨_,_,law,_,move⟩
  exact (ball_lift_iff w law move).mp bx

#print axioms ball_lift_live
#print axioms ball_lift_total
#print axioms lift_diagonal
#print axioms ball_lift_iff
#print axioms signed_orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

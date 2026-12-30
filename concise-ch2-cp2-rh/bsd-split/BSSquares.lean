import BSInverse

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
variable {K L : X → X → X → Prop}


/-- Test squares of rational combinations of the unit and the split row. -/
def BSSquare (Q : X → X → Prop) (e o a x : X) : Prop :=
  ∃ u, BSRow Q e o a u ∧ am_mul Q e o u u x

/-- Read the distance from the opposite split abscissa. -/
def BSFactor (Q : X → X → Prop) (e a x r : X) : Prop :=
  ∃ b, IntrinsicSum Q e b x ∧ IntrinsicSum Q b a r

/-- Compare two readings without a trace, tangent or point premise. -/
def BSAgree (Q : X → X → Prop) (e o a x y : X) : Prop :=
  ∃ r t u, BSFactor Q e a x r ∧ BSFactor Q e a y t ∧
    am_mul Q e o r t u ∧ BSSquare Q e o a u

theorem bs_strip (w : rw_marked Q e o f M D P)
    (aa : am_mul Q e o a a s) (rs : ZRational Q e o s) (na : ¬ ZRational Q e o a)
    (nx : ¬ SameRow Q x o) (hx : BSSquare Q e o a x)
    (xy : am_mul Q e o x y z) : BSSquare Q e o a z ↔ BSSquare Q e o a y := by
  obtain ⟨u,hu,uu⟩ := hx
  have ru := ad_axis w uu
  have nu := fun zero => nx ((am_zero w uu).mpr (.inl zero))
  constructor
  · rintro ⟨v,hv,vv⟩
    obtain ⟨r,hr,ur⟩ := bs_inverse w aa rs na hu nu
    have rr := bs_axis w (ad_axis w aa) hr
    obtain ⟨b,sq,_⟩ := am_total w rr r
    obtain ⟨j,bx,_⟩ := am_total w (am_closed w sq rr) x
    have jj := rr_square_product w sq uu (aq_comm w ur rr) bx
    have be := am_move w bx am_refl am_refl (am_congr w jj am_one_left am_refl am_refl)
    obtain ⟨_,bz,_⟩ := am_total w (ad_axis w bx) z
    have by' := am_move w bz am_refl am_refl (am_rev (am_assoc w be xy am_one_left bz))
    obtain ⟨l,rv,_⟩ := am_total w rr v
    exact ⟨l,bs_mul w aa rs hr hv rv,rr_square_product w sq vv rv by'⟩
  rintro ⟨v,hv,vv⟩
  obtain ⟨l,uv,_⟩ := am_total w ru v
  exact ⟨l,bs_mul w aa rs hu hv uv,rr_square_product w uu vv uv xy⟩

theorem bs_factors (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (na : ¬ ZRational Q e o a) (rx : ZRational Q e o x) :
    (∃ r, BSFactor Q e a x r) ∧ ∀ r, BSFactor Q e a x r →
      BSRow Q e o a r ∧ ¬ SameRow Q r o ∧ ∀ t, BSFactor Q e a x t → SameRow Q r t := by
  have grp := an_group w
  obtain ⟨b,eb⟩ := grp.reversible.onto e x
  obtain ⟨r,ba⟩ := grp.reversible.toProbeSum.total b a
  refine ⟨⟨r,b,eb,ba⟩,?_⟩
  rintro t ⟨d,ed,dt⟩
  have rd := zr_sub w rx (zr_whole w (.inl (count_one w))) ed
  refine ⟨bs_add w (bs_rat w a rd) (bs_gen w ra) dt,
    fun zero => na (zr_neg w rd ((ag_rows w am_refl am_refl zero).mp dt)),?_⟩
  rintro y ⟨u,eu,uy⟩
  exact grp.single ((ag_rows w (grp.cancel ed eu am_refl) am_refl am_refl).mp dt) uy

theorem bs_agree (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (na : ¬ ZRational Q e o a)
    (rx : ZRational Q e o x) (ry : ZRational Q e o y)
    (xr : BSFactor Q e a x r) (yt : BSFactor Q e a y t)
    (rt : am_mul Q e o r t u) :
    BSAgree Q e o a x y ↔ BSSquare Q e o a u := by
  refine ⟨?_,fun sq => ⟨r,t,u,xr,yt,rt,sq⟩⟩
  rintro ⟨_,_,_,xR,yT,prod,v,hv,vv⟩
  have eq := am_congr w prod rt (((bs_factors w ra na rx).2 _ xR).2.2 _ xr)
    (((bs_factors w ra na ry).2 _ yT).2.2 _ yt)
  exact ⟨v,hv,am_move w vv am_refl am_refl eq⟩

#print axioms BSSquare
#print axioms BSFactor
#print axioms BSAgree
#print axioms bs_strip
#print axioms bs_factors
#print axioms bs_agree
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

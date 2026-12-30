import BOReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B p q x y z u v t s : X}

/-- The signed difference between the cubic reading and the squared
    ordinate. The zero row tests the exact equation. -/
def BUError (Q : X → X → Prop) (e o A B x y z : X) : Prop :=
  ∃ r s t u v, hs_cube Q e o x r ∧ am_mul Q e o A x s ∧
    IntrinsicSum Q r s t ∧ IntrinsicSum Q t B u ∧ am_mul Q e o y y v ∧
    IntrinsicSum Q v z u

/-- Squaring the difference gives a count even for signed coefficients. -/
def BUHit (Q : X → X → Prop) (e o A B p t : X) : Prop :=
  ∃ x y z r, BQCell Q e o p t x y ∧ BUError Q e o A B x y z ∧
    am_mul Q e o z z r ∧ CountDvd Q e o p r

theorem bu_error (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hx : Whole Q e o x) (hy : Whole Q e o y) :
    ∃ z, Whole Q e o z ∧ BUError Q e o A B x y z := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨r,cube,_⟩ := denominator_cube w (am_star_axis w (whole_real w hx))
  obtain ⟨s,Ax,_⟩ := am_total w (am_star_axis w (whole_real w hA)) x
  obtain ⟨t,rs⟩ := plus r s
  obtain ⟨u,tB⟩ := plus t B
  obtain ⟨v,yy,_⟩ := am_total w (am_star_axis w (whole_real w hy)) y
  obtain ⟨z,vz⟩ := grp.reversible.onto v u
  obtain ⟨l,vl,_⟩ := grp.inverse v
  have ht := whole_add w (bp_whole_cube w hx cube) (whole_mul w hA hx Ax) rs
  have hl := whole_neg w (whole_mul w hy hy yy) vl
  have hz := whole_add w (whole_add w ht hB tB) hl (ro_back w (an_swap w vz) vl)
  exact ⟨z,hz,r,s,t,u,v,cube,Ax,rs,tB,yy,vz⟩

/-- Agreement of both inputs forces agreement of the signed difference. -/
theorem bu_error_unique (w : rw_marked Q e o f M D P)
    (left : BUError Q e o A B x y z) (right : BUError Q e o A B u v t)
    (xu : SameRow Q x u) (yv : SameRow Q y v) : SameRow Q z t := by
  obtain ⟨a,b,c,d,g,⟨i,xx,xi⟩,Ax,ab,cB,yy,gz⟩ := left
  obtain ⟨l,m,n,r,h,⟨j,uu,uj⟩,Au,lm,nB,vv,ht⟩ := right
  have grp := an_group w
  have al := am_congr w xi uj xu (am_congr w xx uu xu xu)
  have bm := am_congr w Ax Au am_refl xu
  have cn := grp.single ((ag_rows w al bm am_refl).mp ab) lm
  have dr := grp.single ((ag_rows w cn am_refl am_refl).mp cB) nB
  have gh := am_congr w yy vv yv yv
  exact grp.cancel ((ag_rows w gh am_refl am_refl).mp gz) ht dr

theorem bu_hit_move (w : rw_marked Q e o f M D P)
    (hit : BUHit Q e o A B p t) (pq : SameRow Q p q) (ts : SameRow Q t s) :
    BUHit Q e o A B q s := by
  obtain ⟨a,b,c,r,⟨l,le,div⟩,err,cc,pr⟩ := hit
  exact ⟨a,b,c,r,⟨l,(ag_rows w am_refl am_refl ts).mp le,bx_division_move w div pq⟩,
    err,cc,cd_move w pr pq am_refl⟩

#print axioms BUError
#print axioms BUHit
#print axioms bu_error
#print axioms bu_error_unique
#print axioms bu_hit_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

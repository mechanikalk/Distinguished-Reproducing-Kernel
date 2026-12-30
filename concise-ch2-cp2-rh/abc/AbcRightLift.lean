import AbcLegs
import AbcTurnSquare
import AbcLegProduct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- All coordinates refer to the same ordered input and output.
    Retain the exact product together with its radical. -/
def AbcRightLift (Q : X → X → Prop) (e o d a b c n r i j k m s : X) : Prop :=
  ∃ l x y z u v t R S h q g,
    IntrinsicSum Q a c l ∧ am_mul Q e o b l x ∧
    am_mul Q e o a c t ∧ am_mul Q e o d t y ∧
    am_mul Q e o a a u ∧ am_mul Q e o c c v ∧ IntrinsicSum Q u v z ∧
    AbcLegs Q e o i j k x y z ∧ AbcPoint Q e o i j k m s ∧
    (∀ I, Turn Q e o I → AbcTurnSquare Q e o I c a x y z k) ∧
    am_mul Q e o r l R ∧ am_mul Q e o d R S ∧ am_mul Q e o S z h ∧
    rc_count Q e o q ∧ am_mul Q e o r q n ∧ am_mul Q e o h q g ∧
    am_mul Q e o g g m ∧ AbcRadical Q e o h s

theorem abc_add_live (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (na : ¬ SameRow Q a o)
    (sum : IntrinsicSum Q a b c) : ¬ SameRow Q c o :=
  fun co => na (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hb)
    ((ag_rows w am_refl am_refl co).mp sum)).1

theorem abc_right_lift (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e d)
    (odd : ¬ CountDvd Q e o d b) :
    ∃ i j k m s, AbcRightLift Q e o d a b c n r i j k m s := by
  obtain ⟨hc,nc,hn,nn,hr,_⟩ := abc_positive w point
  have ha := point.1
  have hb := point.2.1
  have na := point.2.2.1
  have nb := point.2.2.2.1
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,al⟩ := plus a c
  have hl := count_add w ha hc al
  obtain ⟨u,hu,aa⟩ := cd_mul w ha ha
  obtain ⟨v,hv,cc⟩ := cd_mul w hc hc
  obtain ⟨t,ht,ac⟩ := cd_mul w ha hc
  obtain ⟨x,hx,bl⟩ := cd_mul w hb hl
  obtain ⟨y,hy,dt⟩ := cd_mul w hd ht
  obtain ⟨z,uv⟩ := plus u v
  have hz := count_add w hu hv uv
  have nx := aq_live w bl nb (abc_add_live w ha hc na al)
  have ny := aq_live w dt nd (aq_live w ac na nc)
  obtain ⟨i,_,xx⟩ := cd_mul w hx hx
  obtain ⟨j,_,yy⟩ := cd_mul w hy hy
  obtain ⟨k,_,zz⟩ := cd_mul w hz hz
  have cop := abc_odd_leg w point two odd al bl ac dt
  have ux := abc_square_difference w ha hc point.2.2.2.2.2.1 al aa cc bl
  have dbl := (ri_double w two).mp dt
  have ij := abc_square_join w ha hc aa cc ac ux uv dbl xx yy zz
  obtain ⟨m,s,out⟩ := abc_square_point w hx nx hy ny cop xx yy ij
  obtain ⟨R,hR,rl⟩ := cd_mul w hr hl
  obtain ⟨S,hS,dR⟩ := cd_mul w hd hR
  obtain ⟨h,_,Sz⟩ := cd_mul w hS hz
  obtain ⟨q,hq,_,rq,_⟩ := abc_repeat w hn nn point.2.2.2.2.2.2.2
  obtain ⟨g,hg,gg,rad⟩ := abc_leg_product w point two al bl ac dt xx yy zz hz out rl dR Sz hq rq
  exact ⟨i,j,k,m,s,l,x,y,z,u,v,t,R,S,h,q,g,al,bl,ac,dt,aa,cc,uv,⟨hx,hy,hz,xx,yy,zz⟩,out,
    fun _ turn => abc_turn_square w turn ha hc hx hy aa cc ac ux uv dbl xx yy zz,
    rl,dR,Sz,hq,rq,hg,gg,rad⟩

#print axioms AbcRightLift
#print axioms abc_add_live
#print axioms abc_right_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

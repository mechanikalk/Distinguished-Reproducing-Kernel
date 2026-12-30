import BULine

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X}

/-- Test a rational pair using the same squared difference as the grid.
    Any integral clearing away from p may be used. -/
def BUProbe (Q : X → X → Prop) (e o A B p x y : X) : Prop :=
  ∀ z d u r, BUError Q e o A B x y z → rc_count Q e o d → ¬ CountDvd Q e o p d →
    Whole Q e o u → am_mul Q e o d z u → am_mul Q e o u u r → CountDvd Q e o p r

/-- Every cell contributing to the coefficient uses exactly this test. -/
theorem bu_cell (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : CountPrime Q e o p)
    (cell : BQCell Q e o p t x y) :
    BUHit Q e o A B p t ↔ BUProbe Q e o A B p x y := by
  obtain ⟨_,_,div⟩ := id cell
  obtain ⟨z,hz,err⟩ := bu_error w hA hB (.inl div.2.1) (.inl div.1)
  obtain ⟨s,zz,_⟩ := am_total w (am_star_axis w (whole_real w hz)) z
  constructor
  · rintro ⟨a,b,c,l,other,test,cc,pl⟩ v d u r result hd _ _ du uu
    obtain ⟨ax,by'⟩ := bq_cell_unique w hp.1 other cell am_refl
    have cz := bu_error_unique w test err ax by'
    have ps := cd_move w pl am_refl (am_congr w cc zz cz cz)
    have vz := bu_error_unique w result err am_refl am_refl
    have dz := am_move w du am_refl vz am_refl
    obtain ⟨k,hk,dd⟩ := cd_mul w hd hd
    exact cd_trans w ps ⟨k,hk,aq_comm w (aq_quad w dz dz dd zz uu)
      (cd_axis w (whole_square w hz zz))⟩
  intro probe
  have miss : ¬ CountDvd Q e o p e := by
    rintro ⟨_,hc,pc⟩
    exact hp.2.2.1 (factor_one w hp.1 hc pc).1
  exact ⟨x,y,z,s,cell,err,zz,probe z e z s err (count_one w) miss hz am_one_left zz⟩

/-- A clearing exists for every rational pair, including the misses. -/
theorem bu_clear (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hx : ZRational Q e o x) (hy : ZRational Q e o y) :
    ∃ z, BUError Q e o A B x y z ∧ ZRational Q e o z := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨r,⟨l,xx,xl⟩,_⟩ := denominator_cube w (zr_axis w hx)
  obtain ⟨s,Ax,_⟩ := am_total w (am_star_axis w (whole_real w hA)) x
  obtain ⟨t,rs⟩ := plus r s
  obtain ⟨u,tB⟩ := plus t B
  obtain ⟨v,yy,_⟩ := am_total w (zr_axis w hy) y
  obtain ⟨z,vz⟩ := grp.reversible.onto v u
  have hr := zr_mul w hx (zr_mul w hx hx xx) xl
  have ht := zr_add w hr (zr_mul w (zr_whole w hA) hx Ax) rs
  exact ⟨z,⟨r,s,t,u,v,⟨l,xx,xl⟩,Ax,rs,tB,yy,vz⟩,
    zr_sub w (zr_add w ht (zr_whole w hB) tB) (zr_mul w hy hy yy) vz⟩

#print axioms BUProbe
#print axioms bu_cell
#print axioms bu_clear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

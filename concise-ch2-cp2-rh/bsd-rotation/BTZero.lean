import BTThree
import BTTake

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n p c x y m a s : X}

/-- The grid cells whose abscissa has the blank row. -/
def BTZero (Q : X → X → Prop) (e o p t : X) : Prop :=
  ∃ x y, BQCell Q e o p t x y ∧ SameRow Q x o

theorem bt_zero_move (w : rw_marked Q e o f M D P)
    (h : BTZero Q e o p x) (xy : SameRow Q x y) : BTZero Q e o p y := by
  obtain ⟨u,v,⟨l,le,div⟩,uo⟩ := h
  exact ⟨u,v,⟨l,(ag_rows w am_refl am_refl xy).mp le,div⟩,uo⟩

/-- Reduce any ordinate to its remainder and complete it to p.
    Divisibility of c excludes zero, and oddness excludes coincidence. -/
theorem bt_zero_pair (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (hp : CountPrime Q e o p) (pn : ¬ SameRow Q p n)
    (hc : rc_count Q e o c) (pc : ¬ CountDvd Q e o p c)
    (hx : rc_count Q e o x) (pt : BQPoint Q e o p c o x) :
    ∃ y z, rc_count Q e o y ∧ Smaller Q e o y p ∧ rc_count Q e o z ∧
      Smaller Q e o z p ∧ ¬ SameRow Q y z ∧ IntrinsicSum Q y z p ∧
      BQPoint Q e o p c o y ∧ BQPoint Q e o p c o z := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨_,_,_,⟨_,_,oi⟩,ac,xx,bd⟩ := pt
  have cb := (rc_add_zero w ((am_zero w oi).mpr (.inl am_refl))).mp (an_swap w ac)
  have cd := residue_trans w hp.1 (residue_of_row w hp.1 hp.2.1 hc cb) bd
  obtain ⟨k,y,hk,hy,⟨z,hz,nz,yz⟩,_,pk,ay⟩ := residue_exists w hx hp.1 hp.2.1
  have xy := residue_symm (residue_add_multiple w hy hp.1 hp.2.1 hk pk (an_swap w ay))
  obtain ⟨i,hi,yy⟩ := cd_mul w hy hy
  have ci := residue_trans w hp.1 cd (residue_mul w hp.1 hp.2.1 xy xy xx yy)
  have ny : ¬ SameRow Q y o := fun yo => pc (residue_dvd_transport w hp.1
    (residue_symm ci) (cd_zero w hp.1 ((am_zero w yy).mpr (.inl yo))))
  have diff : ¬ SameRow Q y z := by
    intro eq
    have dbl := (ri_double w two).mpr ((ag_rows w am_refl (am_rev eq) am_refl).mp yz)
    have ne : ¬ SameRow Q n e := fun h => am_one_live w (rc_injective w two (zero e).1 h)
    have ye := (hp.2.2.2 n y (rc_succ (count_one w) two) hy dbl).resolve_left ne
    exact pn (grp.single ((ag_rows w ye (am_trans (am_rev eq) ye) am_refl).mp yz) two)
  obtain ⟨j,hj,zz⟩ := cd_mul w hz hz
  have cube : hs_cube Q e o o o := ⟨o,am_zero_left,am_zero_left⟩
  refine ⟨y,z,hy,⟨z,hz,nz,yz⟩,hz,⟨y,hy,ny,an_swap w yz⟩,diff,yz,
    ⟨o,c,i,cube,(zero c).1,yy,ci⟩,o,c,j,cube,(zero c).1,zz,residue_trans w hp.1 ci ?_⟩
  obtain ⟨t,ht,gap⟩ := rc_distance w hy hz
  obtain ⟨_,_,tp⟩ := cd_mul w ht hp.1
  have prod := aq_comm w tp (cd_axis w hp.1)
  rcases gap with yt|zt
  · exact residue_add_multiple w hi hp.1 hp.2.1 ht prod (bp_square_gap w yy zz yz yt tp)
  exact residue_symm (residue_add_multiple w hj hp.1 hp.2.1 ht prod
    (bp_square_gap w zz yy (an_swap w yz) zt tp))

/-- Remove the two complementary ordinates. Any remaining hit would
    have to repeat one of their two indices. -/
theorem bt_zero_two (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (hp : CountPrime Q e o p) (pn : ¬ SameRow Q p n)
    (hc : rc_count Q e o c) (pc : ¬ CountDvd Q e o p c) (pp : am_mul Q e o p p m)
    (read : CountRead Q e o (fun t => BQHit Q e o p c t ∧ BTZero Q e o p t) m a s)
    (root : ∃ y, rc_count Q e o y ∧ BQPoint Q e o p c o y) : SameRow Q a n := by
  obtain ⟨x,hx,pt⟩ := root
  obtain ⟨y,z,hy,yp,hz,zp,ne,yz,left,right⟩ := bt_zero_pair w two hp pn hc pc hx pt
  have grp := an_group w
  have grid := bq_grid w hp.1 hp.2.1 pp
  have ho : rc_count Q e o o := rc_null am_refl
  have op : Smaller Q e o o p := ⟨p,hp.1,hp.2.1,(grp.reversible.toProbeSum.zero (ra_origin w) p).1⟩
  obtain ⟨i,hi,ni,im,ci,fromI⟩ := grid.2 o y ho hy op yp
  obtain ⟨j,hj,nj,jm,cj,fromJ⟩ := grid.2 o z ho hz op zp
  let H := fun t => BQHit Q e o p c t ∧ BTZero Q e o p t
  have move : ∀ u v, H u → SameRow Q u v → H v :=
    fun _ _ h eq => ⟨bq_hit_move w h.1 eq,bt_zero_move w h.2 eq⟩
  have ji : ¬ SameRow Q j i := fun eq => ne (bq_cell_unique w hp.1 ci cj (am_rev eq)).2
  obtain ⟨b,_,first,be⟩ := bt_take w read move
    (show BQSeen Q e o H m i from ⟨hi,ni,im,⟨o,y,ci,left⟩,o,y,ci,am_refl⟩)
  have shift : ∀ u v, H u ∧ ¬ SameRow Q u i → SameRow Q u v → H v ∧ ¬ SameRow Q v i :=
    fun u v h eq => ⟨move u v h.1 eq,fun vi => h.2 (am_trans eq vi)⟩
  obtain ⟨d,_,second,de⟩ := bt_take w first shift
    (show BQSeen Q e o (fun t => H t ∧ ¬ SameRow Q t i) m j from
      ⟨hj,nj,jm,⟨⟨o,z,cj,right⟩,o,z,cj,am_refl⟩,ji⟩)
  have empty : SameRow Q d o := by
    apply bqp_empty w second
    rintro t ⟨ht,nt,tm,⟨⟨hit,u,v,⟨l,le,div⟩,uo⟩,ti⟩,tj⟩
    have cv : BQCell Q e o p t o v := ⟨l,le,residue_move w div uo⟩
    obtain ⟨r,hr,rp,other,cr,_⟩ := bq_observe w hp grid ho op
      (show BQSeen Q e o (BQHit Q e o p c) m t ∧ ∃ v, BQCell Q e o p t o v from
        ⟨⟨ht,nt,tm,hit⟩,v,cv⟩)
    have yr := (bq_roots w hp ho hy hr yp rp left other).resolve_left
      (fun eq => ti (am_rev (fromI t o r am_refl eq cr)))
    exact tj (am_rev (fromJ t o r am_refl (grp.cancel yz yr am_refl) cr))
  have eb := (rc_add_zero w empty).mp (an_swap w de)
  exact grp.single ((ag_rows w (am_rev eb) am_refl am_refl).mp be) two

/-- The zero column has either no hits or exactly two. The root
    on the right may be represented by any count. -/
theorem bt_zero (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (hp : CountPrime Q e o p) (pn : ¬ SameRow Q p n)
    (hc : rc_count Q e o c) (pc : ¬ CountDvd Q e o p c) (pp : am_mul Q e o p p m)
    (read : CountRead Q e o (fun t => BQHit Q e o p c t ∧ BTZero Q e o p t) m a s) :
    (SameRow Q a o ∧ ¬ ∃ y, rc_count Q e o y ∧ BQPoint Q e o p c o y) ∨
    (SameRow Q a n ∧ ∃ y, rc_count Q e o y ∧ BQPoint Q e o p c o y) := by
  let root := ∃ y, rc_count Q e o y ∧ BQPoint Q e o p c o y
  have cases' : SameRow Q a o ∨ root := by
    refine read (fun _ b _ => SameRow Q b o ∨ root) (fun _ _ _ _ bo _ => .inl bo) ?_
    rintro _ _ _ _ _ _ _ old _ (⟨⟨hit,x,y,cell,xo⟩,_,_⟩|⟨_,jk,_⟩)
    · obtain ⟨_,_,div⟩ := id cell
      exact .inr ⟨y,div.1,bq_point_move w ((bq_hit w hp.1 cell).mp hit) xo am_refl⟩
    rcases old with jo|yes
    · exact .inl (am_trans (am_rev jk) jo)
    exact .inr yes
  have twice := bt_zero_two w two hp pn hc pc pp read
  rcases cases' with ao|yes
  · exact .inl ⟨ao,fun h => ri_two_live w two (am_trans (am_rev (twice h)) ao)⟩
  exact .inr ⟨twice yes,yes⟩

#print axioms BTZero
#print axioms bt_zero_move
#print axioms bt_zero_pair
#print axioms bt_zero_two
#print axioms bt_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

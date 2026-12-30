import BViReturn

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
variable {A B h : X}

/-- The actual affine hits in a fixed column occupy at most two cells.
    If two other ordinates differ from the first, both complete it to p. -/
theorem bgd_room_column (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : CountPrime Q e o p)
    (grid : BQGrid Q e o p m) (two : IntrinsicSum Q e e n)
    (hx : rc_count Q e o x) (xp : Smaller Q e o x p)
    (read : CountRead Q e o (fun t => BUHit Q e o A B p t ∧
      ∃ y, BQCell Q e o p t x y) m c s) : Within Q e o c n := by
  have row (t : X) (seen : BQSeen Q e o (fun i => BUHit Q e o A B p i ∧
      ∃ u, BQCell Q e o p i x u) m t) :
      ∃ y, rc_count Q e o y ∧ Smaller Q e o y p ∧ BUProbe Q e o A B p x y ∧
        BQCell Q e o p t x y ∧
        ∀ r v, SameRow Q y v → BQCell Q e o p r x v → SameRow Q t r := by
    obtain ⟨ht,nt,tm,hit,y,cell⟩ := seen
    obtain ⟨_,_,_,hu,_,⟨b,hb,nb,ub⟩,_,single⟩ := grid.1 t ht nt tm
    have uy := (single t x y am_refl cell).2
    have hy := count_move w hu uy
    have yp : Smaller Q e o y p := ⟨b,hb,nb,(ag_rows w uy am_refl am_refl).mp ub⟩
    obtain ⟨_,_,_,_,_,index⟩ := grid.2 x y hx hy xp yp
    refine ⟨y,hy,yp,(bu_cell w hA hB hp cell).mp hit,cell,?_⟩
    exact fun r v yv other => am_trans (am_rev (index t x y am_refl am_refl cell))
      (index r x v am_refl yv other)
  refine (bq_few w two read ?_).1
  intro a b r ha hb hr ab ar br
  obtain ⟨u,hu,up,one,_,fromU⟩ := row a ha
  obtain ⟨v,hv,vp,other,cv,fromV⟩ := row b hb
  obtain ⟨z,hz,zp,last,cz,_⟩ := row r hr
  have uv := (bl_bound_roots w hA hB hp hx hu hv up vp one other).resolve_left
    (fun eq => ab (fromU b v eq cv))
  have uz := (bl_bound_roots w hA hB hp hx hu hz up zp one last).resolve_left
    (fun eq => ar (fromU r z eq cz))
  exact br (fromV r z ((an_group w).cancel uv uz am_refl) cz)

/-- At almost every prime, the saving at depth zero leaves at least
    three affine hits. Removing the column of one hit leaves another. -/
theorem bgd_room (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) :
    BVOutside Q e o (fun p => ∃ m t s x y a b, am_mul Q e o p p m ∧
      BQCell Q e o p t x y ∧ BQCell Q e o p s a b ∧
      Smaller Q e o x p ∧ Smaller Q e o a p ∧
      BQSeen Q e o (BUHit Q e o A B p) m t ∧
      BQSeen Q e o (BUHit Q e o A B p) m s ∧ ¬ SameRow Q x a) := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have data := bu_data w (bu_law w hA hB hh)
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨n,two⟩ := plus e e
  have hn := rc_succ (count_one w) two
  obtain ⟨d,u,hd,_,du,save⟩ := bcv_saving w hA hB mask nh
  have room := bcv_room w data hd du save hn
  refine bv_map (bv_join w (bv_keep hh nh) room) ?_
  rintro p hp ⟨keep,b,r,_,br,rn,box⟩
  obtain ⟨a,pa⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨_,m,c,l,sq,read,ca⟩ := bcv_trace w hA hB hh hp keep pa
  have many : ¬ Within Q e o c n := by
    intro few
    obtain ⟨v,bn⟩ := plus b n
    exact read_no_back w ⟨e,count_one w,am_one_live w,bp_swap w br rn bn⟩
      (bds_harmonic_add w few (bk_upper w (box a pa)) ca (an_swap w bn))
  have grid := bq_grid w hp.1 hp.2.1 sq
  rcases bt_pick w read with co|⟨t,ht,nt,tm,hit⟩
  · exact (many ⟨n,hn,an_swap w ((rc_add_zero w co).mpr am_refl)⟩).elim
  obtain ⟨x,y,hx,_,xp,_,cell,_⟩ := grid.1 t ht nt tm
  let vert := fun i => ∃ v, BQCell Q e o p i x v
  have test : ∀ i, BQSeen Q e o (BUHit Q e o A B p) m i → vert i ∨ ¬ vert i := by
    rintro i ⟨_,_,_,u,v,_,_,uv,_⟩
    rcases hs_row_cases w u x with ux|ne
    · obtain ⟨j,ji,div⟩ := uv
      exact .inl ⟨v,j,ji,residue_move w div ux⟩
    refine .inr ?_
    rintro ⟨_,other⟩
    exact ne (bq_cell_unique w hp.1 uv other am_refl).1
  obtain ⟨j,L,k,K,col,other,jk⟩ := bqp_partition w test read
  have cap := bgd_room_column w hA hB hp grid two hx xp col
  rcases bt_pick w other with ko|⟨s,hs,ns,sm,hit',off⟩
  · exact (many (within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_rev ((rc_add_zero w ko).mp jk))⟩ cap)).elim
  obtain ⟨a',b',_,_,ap,_,next,_⟩ := grid.1 s hs ns sm
  refine ⟨m,t,s,x,y,a',b',sq,cell,next,xp,ap,⟨ht,nt,tm,hit⟩,⟨hs,ns,sm,hit'⟩,?_⟩
  intro xa
  obtain ⟨j,js,div⟩ := next
  exact off ⟨b',j,js,residue_move w div (am_rev xa)⟩

#print axioms bgd_room_column
#print axioms bgd_room
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

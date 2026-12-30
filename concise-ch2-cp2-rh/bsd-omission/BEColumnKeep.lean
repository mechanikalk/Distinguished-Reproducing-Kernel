import BEBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B h g a b c d i j k l m n p q r s t u v x y z N Z : X}

/-- Every block of an index missed by p survives the larger mask.
    This argument only needs the divisibility of the masks. -/
theorem be_keep (w : rw_marked Q e o f M D P)
    (_hA : Whole Q e o A) (_hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hp : CountPrime Q e o p) (ph : am_mul Q e o p h g)
    (nx : ¬ CountDvd Q e o p x) (hit : BUCoeff Q e o A B h x y) :
    BUCoeff Q e o A B g x y := by
  refine hit (fun n v => ¬ CountDvd Q e o p n → BUCoeff Q e o A B g n v)
    (fun _ _ ne ve _ => bu_start ne ve) ?_ nx
  intro q k d b n u v t block loc ih uv pn
  obtain ⟨hd,_,_,_,_,qd,_⟩ := bx_block_info w block
  obtain ⟨hq,_,_,hb,_,db⟩ := id block
  have pb : ¬ CountDvd Q e o p b := fun div =>
    pn (cd_trans w div ⟨d,hd,aq_comm w db (cd_axis w hb)⟩)
  refine bu_push block ?_ (ih pb) uv
  rcases loc with ⟨qh,uo⟩|⟨miss,read⟩
  · exact .inl ⟨cd_trans w qh ⟨p,hp.1,aq_comm w ph (cd_axis w hh)⟩,uo⟩
  refine .inr ⟨?_,read⟩
  intro qg
  have qp := bhc_prime w hq hp ((count_euclid w hq hp.1 hh ph qg).resolve_right miss)
  exact pn (cd_trans w (cd_move w qd qp am_refl) ⟨b,hb,db⟩)

/-- The affine count c is between zero and twice the side. Thus
    the displacement from c to the side lies in the box of radius p. -/
theorem be_column_box (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (fp : BUCoeff Q e o A B h p a) : Box Q e o a p := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨N,grid,hN,_⟩ := bu_count w hA hB hp
  obtain ⟨R,ep⟩ := plus e p
  obtain ⟨u,first,Nu⟩ := bu_prime w hp hN grid keep ep
  have ua := bu_unique w (bu_law w hA hB hh) first fp
  obtain ⟨_,c,_,sq,scan,ce⟩ := bv_first grid
  have ca := an_swap w (az_difference w ((ag_rows w am_refl ua am_refl).mp Nu)
    ep (an_swap w ce))
  obtain ⟨r,hr,cr|pr⟩ := rc_distance w (count_read_counts w scan).2.1 hp.1
  · exact ⟨r,hr,⟨c,(count_read_counts w scan).2.1,an_swap w cr⟩,
      .inl (grp.cancel ca cr am_refl)⟩
  obtain ⟨d,pp⟩ := plus p p
  obtain ⟨b,hb,cb⟩ := bl_bound w hA hB hp sq scan pp
  have rb := an_swap w (az_difference w cb pp pr)
  have ra := an_swap w (az_difference w ca (grp.reversible.toProbeSum.zero (ra_origin w) p).2 pr)
  exact ⟨r,hr,⟨b,hb,rb⟩,.inr ra⟩

#print axioms be_keep
#print axioms be_column_box
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

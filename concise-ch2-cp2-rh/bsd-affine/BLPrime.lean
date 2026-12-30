import BLBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p u v x : X} {F G : X → X → Prop}

/-- At the unit the one spacing must return the unit. -/
theorem bl_one (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (unit : F e e) (coeff : BOData Q e o G) (ret : BLReturn Q e o F G)
    (gx : G e x) : SameRow Q x e := by
  have he := count_one w
  have ne := am_one_live w
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨b,fb⟩ := data.1 e he ne
  have eb := data.2.2 e e e b he ne am_refl unit fb
  have rx := am_star_axis w (whole_real w (coeff.2.1 e x he ne gx))
  have term : BLTerm Q e o F G e e x := ⟨x,b,gx,.inl ⟨e,he,am_one_left,fb⟩,
    am_move w (am_one_right w rx) am_refl eb am_refl⟩
  exact ret e x he ne (bo_next (rc_null am_refl) (bo_start am_refl am_refl) (zero e).1
    (.inl ⟨cd_zero w he am_refl,x,term,(zero x).1⟩))

/-- At a prime only the first and last spacings contribute. They
    supply the original reading and the weight at that prime. -/
theorem bl_prime (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (unit : F e e) (coeff : BOData Q e o G) (ret : BLReturn Q e o F G)
    (hp : CountPrime Q e o p) (fp : F p u) (gp : G p v) : IntrinsicSum Q u v p := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨n,hn,np⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have nn : ¬ SameRow Q n o :=
    fun no => hp.2.2.1 (am_rev ((rc_add_zero w no).mp (an_swap w np)))
  have before : BOScan Q e o (fun m t => BLTerm Q e o F G m p t) o n u := by
    refine rc_induct hn (fun i => (¬ SameRow Q i o) → Smaller Q e o i p →
      BOScan Q e o (fun m t => BLTerm Q e o F G m p t) o i u) ?_ ?_ nn
      ⟨e,count_one w,am_one_live w,np⟩
    · exact fun _ io ni => (ni io).elim
    intro a b ha ih ab nb bp
    have hb := rc_succ ha ab
    obtain ⟨z,gz⟩ := coeff.1 b hb nb
    rcases hs_row_cases w a o with ao|na
    · have be := am_rev ((rc_add_zero w ao).mp (an_swap w ab))
      obtain ⟨r,gr⟩ := coeff.1 e (count_one w) (am_one_live w)
      have ze := am_trans (coeff.2.2 b e z r hb nb be gz gr) (bl_one w data unit coeff ret gr)
      have term : BLTerm Q e o F G b p u :=
        ⟨z,u,gz,.inl ⟨p,hp.1,am_move w am_one_left (am_rev be) am_refl am_refl,fp⟩,
          am_move w am_one_left (am_rev ze) am_refl am_refl⟩
      exact bo_next ha (bo_start ao am_refl) ab
        (.inl ⟨cd_zero w hb am_refl,u,term,(zero u).1⟩)
    have miss : ¬ CountDvd Q e o b p := by
      rintro ⟨k,hk,bk⟩
      have ke := (hp.2.2.2 b k hb hk bk).resolve_left
        (fun be => na (rc_injective w ab (zero e).1 be))
      have eq := am_congr w (am_one_right w (cd_axis w hb)) bk am_refl (am_rev ke)
      exact read_no_back w bp ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩
    have rz := am_star_axis w (whole_real w (coeff.2.1 b z hb nb gz))
    have term : BLTerm Q e o F G b p o := ⟨z,o,gz,.inr ⟨miss,am_refl⟩,am_zero_right w rz⟩
    exact bo_next ha (ih na (read_smaller_back w ab bp)) ab
      (.inl ⟨cd_zero w hb am_refl,o,term,(zero u).2⟩)
  have rv := am_star_axis w (whole_real w (coeff.2.1 p v hp.1 hp.2.1 gp))
  have last : BLTerm Q e o F G p p v := ⟨v,e,gp,
    .inl ⟨e,count_one w,am_one_right w (cd_axis w hp.1),unit⟩,am_one_right w rv⟩
  obtain ⟨t,uv⟩ := grp.reversible.toProbeSum.total u v
  have tp := ret p t hp.1 hp.2.1 (bo_next hn before np
    (.inl ⟨cd_zero w hp.1 am_refl,v,last,uv⟩))
  exact (ag_rows w am_refl am_refl tp).mp uv

#print axioms bl_one
#print axioms bl_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

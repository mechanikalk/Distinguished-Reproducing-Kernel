import BLBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B p x y u i j s : X}

/-- Two counts reaching the same row after adding signed multiples
    of the prime have the same remainder. -/
theorem bl_bound_gap (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hy : rc_count Q e o y) (hu : rc_count Q e o u)
    (pi' : BPEven Q e o p i) (pj : BPEven Q e o p j)
    (yi : IntrinsicSum Q y i s) (uj : IntrinsicSum Q u j s) :
    CongruentCount Q e o p y u := by
  obtain ⟨d,hd,yd|ud⟩ := rc_distance w hy hu
  · have div := bp_even_diff w pi' pj (an_swap w (az_difference w uj yi yd))
    obtain ⟨k,hk,pk⟩ := bp_even_count w hp hd div
    exact residue_add_multiple w hy hp.1 hp.2.1 hk pk yd
  have div := bp_even_diff w pj pi' (an_swap w (az_difference w yi uj ud))
  obtain ⟨k,hk,pk⟩ := bp_even_count w hp hd div
  exact residue_symm (residue_add_multiple w hu hp.1 hp.2.1 hk pk ud)

/-- At fixed x the cubic row may be signed. The two squared ordinates
    are counts, so compare them using the first square as the common
    target in the earlier two-root test at the blank abscissa. -/
theorem bl_bound_roots (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (hu : rc_count Q e o u)
    (yp : Smaller Q e o y p) (up : Smaller Q e o u p)
    (left : BUProbe Q e o A B p x y) (right : BUProbe Q e o A B p x u) :
    SameRow Q y u ∨ IntrinsicSum Q y u p := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨r,cube,_⟩ := denominator_cube w (cd_axis w hx)
  obtain ⟨b,Ax,_⟩ := am_total w (am_star_axis w (whole_real w hA)) x
  obtain ⟨t,rb⟩ := plus r b
  obtain ⟨S,tB⟩ := plus t B
  have pe := bp_odd_one w hp
  have miss : ¬ CountDvd Q e o p e := by
    rintro ⟨k,hk,pk⟩
    exact pe ⟨k,.inl hk,pk⟩
  have read {v : X} (hv : rc_count Q e o v) (pt : BUProbe Q e o A B p x v) :
      ∃ d z, am_mul Q e o v v d ∧ IntrinsicSum Q d z S ∧ BPEven Q e o p z := by
    obtain ⟨d,_,vv⟩ := cd_mul w hv hv
    obtain ⟨z,dz⟩ := grp.reversible.onto d S
    have err : BUError Q e o A B x v z := ⟨r,b,t,S,d,cube,Ax,rb,tB,vv,dz⟩
    obtain ⟨l,hl,other⟩ := bu_error w hA hB (.inl hx) (.inl hv)
    have hz := bo_whole w hl (bu_error_unique w other err am_refl am_refl)
    obtain ⟨a,zz,_⟩ := am_total w (am_star_axis w (whole_real w hz)) z
    obtain ⟨k,hk,pk⟩ := pt z e z a err (count_one w) miss hz am_one_left zz
    exact ⟨d,z,vv,dz,(bp_even_product w hp hz hz zz ⟨k,.inl hk,pk⟩).elim
      (fun h => h) (fun h => h)⟩
  obtain ⟨d,_,yy,di,pi'⟩ := read hy left
  obtain ⟨a,_,uu,aj,pj⟩ := read hu right
  have hd := count_mul w hy hy yy
  have da := bl_bound_gap w hp hd (count_mul w hu hu uu) pi' pj di aj
  have od := (grp.reversible.toProbeSum.zero (ra_origin w) d).1
  exact bq_roots (x:=o) (c:=d) w hp (rc_null am_refl) hy hu yp up
    ⟨o,d,d,⟨o,am_zero_left,am_zero_left⟩,od,yy,residue_refl w hd hp.1 hp.2.1⟩
    ⟨o,d,a,⟨o,am_zero_left,am_zero_left⟩,od,uu,da⟩

#print axioms bl_bound_gap
#print axioms bl_bound_roots
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import BYcAlignScan

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G H : X → X → Prop}
variable {e o f A B g g' p i j n N l f₀ x y z u a b c d : X}

/-- At depth i a zero prime entry fixes the original entry at −i.
    Omitting that prime before the passes contributes the two earlier
    signed reciprocal scans, through n and j respectively. -/
theorem byc_align (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hg : rc_count Q e o g)
    (hp : CountPrime Q e o p) (pg : ¬ CountDvd Q e o p g) (prod : am_mul Q e o p g g')
    (path : BORepeat Q e o (BUCoeff Q e o A B g) i G)
    (next : BORepeat Q e o (BUCoeff Q e o A B g') i H)
    (fp : BUCoeff Q e o A B g p f₀) (neg : IntrinsicSum Q f₀ i o)
    (hi : rc_count Q e o i) (hj : rc_count Q e o j)
    (np : am_mul Q e o p j n) (pn : am_mul Q e o p n N)
    (hl : rc_count Q e o l) (cover : BACovers Q e o N l)
    (low : BOScan Q e o (BSpSlice Q e o G l) o j x)
    (mid : BOScan Q e o (BSpSlice Q e o G l) o n y)
    (high : BOScan Q e o (BSpSlice Q e o G l) o N z)
    (out : BOScan Q e o (BSpSlice Q e o H l) o N u)
    (pz : am_mul Q e o p z a) (iy : am_mul Q e o i y b)
    (pu : am_mul Q e o p u d) (sum : IntrinsicSum Q a b c) :
    IntrinsicSum Q c x d := by
  have src := bu_data w (bu_law w hA hB hg)
  have dst := bu_data w (bu_law w hA hB (count_mul w hp.1 hg prod))
  have data := (bo_layer w src path).2
  have final := (bo_layer w dst next).2
  have hf : Whole Q e o f₀ := .inr ⟨i,hi,an_swap w neg⟩
  obtain ⟨I,route,law⟩ := be_walk w src dst hp.1 hp.2.1 hf
    (be_column w hA hB hg hp pg prod fp).2 path
  have agree := (bo_layers w dst dst route next am_refl).mpr
    (fun t _ _ ht nt => dst.2.2 t t _ _ ht nt am_refl)
  have filter : BEFilter Q e o p f₀ G H := by
    intro t r s v k ht nt tr ts tv tk
    obtain ⟨q,tq⟩ := (bo_layer w dst route).2.1 t ht nt
    exact be_scan_move w (law t r s v q ht nt tr ts tv tq) am_refl am_refl am_refl
      (agree t q k ht nt tq tk)
  obtain ⟨r,s,t,first,second,last,m,k,v,ps,fr,zm,tk⟩ :=
    byc_align_scan w data final hp.1 hp.2.1 hf filter high
  have hn := count_mul w hp.1 hj np
  have nN := be_mono w hn (be_pos w hp.1 hp.2.1) (am_one_right w (cd_axis w hn))
    (aq_comm w pn (cd_axis w hn))
  have once := bk_stride w data hp.1 hp.2.1
  obtain ⟨q,_,_,_,_,stride,_⟩ := bpz_fixed w once n l hn hl
    (fun i hi ni bound => cover i hi ni (within_trans w bound nN))
  have pr := byc_align_stride w data hp.1 hp.2.1 hl hn pn mid first
  have pq := byc_align_stride w data hp.1 hp.2.1 hl hj np low stride
  have ps' := byc_align_stride w once hp.1 hp.2.1 hl hn pn stride second
  have pm := am_move w pq am_refl (am_congr w ps' ps am_refl am_refl) am_refl
  have pt := am_move w pu am_refl (bcn_mean_equal w final am_refl out last) am_refl
  obtain ⟨r₁,pk,_⟩ := am_total w (cd_axis w hp.1) k
  obtain ⟨v₁,pv,_⟩ := am_total w (cd_axis w hp.1) v
  have cancel := ad_right w (an_group w) neg (packet_commute w pr fr pk) iy am_zero_left
  exact bp_swap w (ag_distrib w zm pz pm pv) (ro_back w (ag_distrib w tk pt pk pv) cancel) sum

#print axioms byc_align
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

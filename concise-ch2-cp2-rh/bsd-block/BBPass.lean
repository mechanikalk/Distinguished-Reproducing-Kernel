import BAReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {F : X → X → Prop}
variable {e o f p k d b m x y i u v r : X}

/-- Restrict the inputs to multiples of a fixed positive count. -/
theorem bb_pass_data (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o) :
    BOData Q e o (fun a z => ∃ t, am_mul Q e o b a t ∧ F t z) := by
  refine ⟨?_,?_,?_⟩
  · intro a ha na
    obtain ⟨t,ht,ba⟩ := cd_mul w hb ha
    obtain ⟨z,tz⟩ := data.1 t ht (aq_live w ba nb na)
    exact ⟨z,t,ba,tz⟩
  · rintro a z ha na ⟨t,ba,tz⟩
    exact data.2.1 t z (count_mul w hb ha ba) (aq_live w ba nb na) tz
  rintro a c z s ha na ac ⟨t,ba,tz⟩ ⟨j,bc,js⟩
  exact data.2.2 t j z s (count_mul w hb ha ba) (aq_live w ba nb na)
    (am_congr w ba bc am_refl ac) tz js

/-- A divisor new at y = p x has a cofactor missing p. The full
    power of p dividing y must therefore divide the new divisor. -/
theorem bb_pass_cover (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k b) (px : am_mul Q e o p x y)
    (ny : ¬ SameRow Q y o) (by' : CountDvd Q e o b y)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (iy : CountDvd Q e o i y) (ix : ¬ CountDvd Q e o i x) : CountDvd Q e o b i := by
  obtain ⟨c,hc,ic⟩ := iy
  have pc : ¬ CountDvd Q e o p c := by
    rintro ⟨s,hs,ps⟩
    obtain ⟨j,_,is'⟩ := cd_mul w hi hs
    have jx := (am_cancel w hp.2.1 (packet_commute w is' ps ic) px).mpr am_refl
    exact ix ⟨s,hs,am_move w is' am_refl am_refl jx⟩
  obtain ⟨l,ti⟩ := tally_exists w (hit_weight w p) hi ni
  obtain ⟨a,tc⟩ := tally_exists w (hit_weight w p) hc (fun co => ny ((am_zero w ic).mpr (.inr co)))
  have ao := (hs_row_cases w a o).resolve_right (fun na => pc ((multiplicity_support w hp tc).mpr na))
  have ty := tally_product w ti tc ic ((rc_add_zero w ao).mpr am_refl)
  exact (multiplicity_power_test w hp ti pow).mpr ((multiplicity_power_test w hp ty pow).mp by')

/-- In the unit column, spacing i contributes its coefficient at
    every multiple and a blank everywhere else. -/
theorem bb_pass_value (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (read : BLTerm Q e o (BAOnes Q e) F i x u) :
    (CountDvd Q e o i x → ∀ t, F i t → SameRow Q u t) ∧
    (¬ CountDvd Q e o i x → SameRow Q u o) := by
  obtain ⟨a,c,ia,ic,ac⟩ := read
  rcases ic with ⟨d,hd,id',ce⟩|⟨miss,co⟩
  · have ua := am_congr w ac (am_one_right w (ad_axis w ac)) am_refl ce
    exact ⟨fun _ t it => am_trans ua (data.2.2 i i a t hi ni am_refl ia it),
      fun no => (no ⟨d,hd,id'⟩).elim⟩
  exact ⟨fun hit => (miss hit).elim,fun _ => (am_zero w ac).mpr (.inr co)⟩

/-- Split the common scan at y into the old divisors of x and the
    new divisors carrying the entire power b. -/
theorem bb_pass (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k d) (pd : am_mul Q e o p d b)
    (hm : rc_count Q e o m) (pm : ¬ CountDvd Q e o p m)
    (dm : am_mul Q e o d m x) (bm : am_mul Q e o b m y)
    (left : BODiv Q e o F x u) (right : BODiv Q e o F y v)
    (line : BODiv Q e o (fun a z => ∃ t, am_mul Q e o b a t ∧ F t z) m r) :
    IntrinsicSum Q u r v := by
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  have nm := fun mo => pm (cd_zero w hp.1 mo)
  have hb := count_mul w hp.1 hd pd
  have nb := aq_live w pd hp.2.1 nd
  have hx := count_mul w hd hm dm
  have nx := aq_live w dm nd nm
  have hy := count_mul w hb hm bm
  have ny := aq_live w bm nb nm
  have px := bhc_assoc w pd dm bm
  have xy : CountDvd Q e o x y := ⟨p,hp.1,aq_comm w px (cd_axis w hx)⟩
  have bx : ¬ CountDvd Q e o b x := by
    rintro ⟨s,hs,bs⟩
    obtain ⟨a,_,ps⟩ := cd_mul w hp.1 hs
    have da := bhc_assoc w (aq_comm w pd (cd_axis w hd)) ps bs
    exact pm ⟨s,hs,am_move w ps am_refl am_refl ((am_cancel w nd da dm).mpr am_refl)⟩
  obtain ⟨j,kj⟩ := (an_group w).reversible.toProbeSum.total k e
  have pb := rpow_succ pow kj pd
  have fixed := bb_pass_data w data hb nb
  have extra := bk_stride w fixed hb nb
  obtain ⟨s,read⟩ := (bo_repeat_data w extra).1 y hy ny
  have sr := be_scan_stride w fixed hb nb y s r hy ny read (.inl ⟨m,hm,bm,line⟩)
  have old := bl_cols w (ba_ones w) data hx nx
  have more := bl_cols w (ba_ones w) extra hy ny
  have full := bl_cols w (ba_ones w) data hy ny
  obtain ⟨a,scan⟩ := bo_exists w old (rc_null am_refl) hy
  obtain ⟨c,part⟩ := bo_exists w more (rc_null am_refl) hy
  obtain ⟨z,all⟩ := bo_exists w full (rc_null am_refl) hy
  have au := ba_fold_column w data hx nx (divisor_within w hx ny xy) scan left
  have cr := am_trans (ba_fold_column w extra hy ny (bo_inside w) part read) sr
  have zv := ba_fold_column w data hy ny (bo_inside w) all right
  refine (ag_rows w au cr zv).mp (bk_sum w more full ?_ scan part all)
  intro i l h g hi ni il ih ig
  have first := bb_pass_value w data hi ni il
  have second := bb_pass_value w extra hi ni ih
  have last := bb_pass_value w data hi ni ig
  obtain ⟨t,it⟩ := data.1 i hi ni
  rcases cd_decide w hi hx with ix|miss
  · have iy := cd_trans w ix xy
    have ho := second.1 iy o (.inr ⟨fun bi => bx (cd_trans w bi ix),am_refl⟩)
    exact (rc_add_zero w ho).mpr (am_trans (first.1 ix t it) (am_rev (last.1 iy t it)))
  refine an_swap w ((rc_add_zero w (first.2 miss)).mpr ?_)
  rcases cd_decide w hi hy with iy|no
  · obtain ⟨q,hq,bq⟩ := bb_pass_cover w hp pb px ny ⟨m,hm,bm⟩ hi ni iy miss
    exact am_trans (second.1 iy t (.inl ⟨q,hq,bq,i,bq,it⟩)) (am_rev (last.1 iy t it))
  exact am_trans (second.2 no) (am_rev (last.2 no))

#print axioms bb_pass_data
#print axioms bb_pass_cover
#print axioms bb_pass_value
#print axioms bb_pass
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

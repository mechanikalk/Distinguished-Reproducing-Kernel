import BBReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {F G : X → X → Prop} {L : X → X → X → Prop}
variable {e o f A B h d i k m n p x y z : X}

theorem bsp_factor_unit (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (de : SameRow Q d e) (dm : am_mul Q e o d m n)
    (dx : F d x) (my : F m y) (nz : F n z) : am_mul Q e o x y z := by
  have ex := data.2.2 e d e x (count_one w) (am_one_live w) (am_rev de) one dx
  have mn := am_congr w am_one_left dm (am_rev de) am_refl
  exact am_move w am_one_left ex am_refl (data.2.2 m n y z hm nm mn my nz)

/-- Strip the specified prime from the product. Pushing its block onto
    the unit reads the very coefficient at the isolated power. -/
theorem bsp_factor_base (w : rw_marked Q e o f M D P)
    (law : BULaw Q e o L) : BBFactors Q e o (BUProduct Q e o L) := by
  intro p k d m n x y z hp pow hm pm dm dx my nz
  rcases hs_row_cases w k o with ko|nk
  · exact bsp_factor_unit w (bu_data w law) (bu_start am_refl am_refl) hm
      (fun mo => pm (cd_zero w hp.1 mo)) ((rpow_zero_iff w (cd_axis w hp.1) ko).mp pow)
      dm dx my nz
  have block : BXBlock Q e o p k d m n := ⟨hp,nk,pow,hm,pm,dm⟩
  obtain ⟨_,_,_,_,_,pd,_⟩ := bx_block_info w block
  have pn := cd_trans w pd (show CountDvd Q e o d n from ⟨m,hm,dm⟩)
  obtain ⟨j,b,a,u,v,other,loc,prev,uv⟩ := bu_strip w law nz hp pn
  obtain ⟨_,db,ma⟩ := bx_block_same w block other
  have hb := (bx_block_info w other).1
  have miss : ¬ CountDvd Q e o p e := by
    rintro ⟨_,hc,pc⟩
    exact hp.2.2.1 (factor_one w hp.1 hc pc).1
  have bu : BUProduct Q e o L b u :=
    bu_push ⟨hp,other.2.1,other.2.2.1,count_one w,miss,am_one_right w (cd_axis w hb)⟩
      loc (bu_start am_refl am_refl) (am_one_right w (ad_axis w uv))
  exact am_move w uv (bu_unique w law bu (bu_move w dx db am_refl))
    (bu_unique w law prev (bu_move w my ma am_refl)) am_refl

/-- All divisors encountered in the cofactor scan miss p. Scaling each
    hit by the coefficient at d therefore produces the scan at multiples of d. -/
theorem bsp_factor_line (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (fac : BBFactors Q e o F)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k d)
    (pm : ¬ CountDvd Q e o p m) (dx : F d x) (read : BODiv Q e o F m y) :
    ∃ r, BODiv Q e o (fun a z => ∃ t, am_mul Q e o d a t ∧ F t z) m r ∧
      am_mul Q e o x y r := by
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  have rx := am_star_axis w (whole_real w (data.2.1 d x hd nd dx))
  let H := fun a z => ∃ t, am_mul Q e o d a t ∧ F t z
  have col : BOData Q e o H := bb_pass_data w data hd nd
  refine read (fun i v => ∃ r, BOScan Q e o H m i r ∧ am_mul Q e o x v r) ?_ ?_
  · intro i v io vo
    exact ⟨o,bo_start io am_refl,am_move w (am_zero_right w rx) am_refl (am_rev vo) am_refl⟩
  rintro a b u v ha ⟨r,prev,xu⟩ ab (⟨hit,i,bi,ui⟩|⟨miss,uv⟩)
  · have hb := rc_succ ha ab
    obtain ⟨j,t,dt,tj⟩ := col.1 b hb (roc_live w ha ab)
    have xi := fac p k d b t x i j hp pow hb (fun pb => pm (cd_trans w pb hit)) dt dx bi tj
    obtain ⟨s,xv,_⟩ := am_total w rx v
    exact ⟨s,bo_next ha prev ab (.inl ⟨hit,j,⟨t,dt,tj⟩,ag_distrib w ui xu xi xv⟩),xv⟩
  exact ⟨r,bo_next ha prev ab (.inr ⟨miss,am_refl⟩),am_move w xu am_refl uv am_refl⟩

/-- Advancing one power adds precisely the scaled cofactor scan.
    The isolated power adds one coefficient at the same step. -/
theorem bsp_factor_pass (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (fac : BBFactors Q e o F) :
    BBFactors Q e o (BODiv Q e o F) := by
  intro p k d m n x y z hp pow hm pm dm dx my nz
  have nm := fun mo => pm (cd_zero w hp.1 mo)
  have out := bo_repeat_data w data
  have first : BODiv Q e o F e e := bo_initial w (cd_self w (count_one w)) one
  refine rpow_induct pow (fun _ b => ∀ n x z, am_mul Q e o b m n →
    BODiv Q e o F b x → BODiv Q e o F n z → am_mul Q e o x y z) ?_ ?_ n x z dm dx nz
  · intro _ b _ be n x z bm bx nz
    exact bsp_factor_unit w out first hm nm be bm bx my nz
  intro i j a b old ih ij pa n x z bm bx nz
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp old p).1 am_refl)
  obtain ⟨c,hc,ac⟩ := cd_mul w ha hm
  obtain ⟨u,au⟩ := out.1 a ha na
  obtain ⟨v,cv⟩ := out.1 c hc (aq_live w ac na nm)
  obtain ⟨s,bs⟩ := data.1 b (count_mul w hp.1 ha pa) (aq_live w pa hp.2.1 na)
  obtain ⟨r,line,sy⟩ := bsp_factor_line w data fac hp (rpow_succ old ij pa) pm bs my
  have vr := bb_pass w data hp old pa hm pm ac bm cv nz line
  have us := bv_power w data hp old pa au bs bx
  obtain ⟨t,xy,_⟩ := am_total w (am_star_axis w (whole_real w (bo_signed w data bx))) y
  have vt := ad_right w (an_group w) us (ih c u v ac au cv) sy xy
  exact am_move w xy am_refl am_refl ((an_group w).single vt vr)

theorem bsp_factor (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) : BBFactors Q e o G := by
  have law := bu_law w hA hB hh
  refine (path (fun _ H => BOData Q e o H ∧ H e e ∧ BBFactors Q e o H)
    (fun _ _ => ⟨bu_data w law,bu_start am_refl am_refl,bsp_factor_base w law⟩) ?_).2.2
  rintro _ _ H ⟨data,one,fac⟩ _
  exact ⟨bo_repeat_data w data,bo_initial w (cd_self w (count_one w)) one,
    bsp_factor_pass w data one fac⟩

/-- A negative product has a negative reading at a positive power of a
    prime dividing the input. Descend only when the isolated block is a count. -/
theorem bsp_prime_factor (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e) (fac : BBFactors Q e o G)
    (hn : rc_count Q e o n) (nz : ¬ SameRow Q n o)
    (nx : G n x) (neg : Smaller Q e o x o) :
    ∃ p k d y, CountPrime Q e o p ∧ CountDvd Q e o p n ∧ rpow_at Q e o p k d ∧
      ¬ SameRow Q k o ∧ G d y ∧ Smaller Q e o y o := by
  have sign : ∀ u, Whole Q e o u → rc_count Q e o u ∨ Smaller Q e o u o := by
    rintro u (hu|⟨v,hv,vu⟩)
    · exact .inl hu
    rcases hs_row_cases w v o with vo|nv
    · exact .inl (rc_null ((rc_add_zero w vo).mp (an_swap w vu)))
    exact .inr ⟨v,hv,nv,an_swap w vu⟩
  refine row_count_descent w (fun n => ∀ x, ¬ SameRow Q n o → G n x →
    Smaller Q e o x o → ∃ p k d y, CountPrime Q e o p ∧ CountDvd Q e o p n ∧
      rpow_at Q e o p k d ∧ ¬ SameRow Q k o ∧ G d y ∧ Smaller Q e o y o) ?_ hn x nz nx neg
  intro n hn ih x nz nx neg
  have bad : ¬ rc_count Q e o x := fun hx => read_no_back w neg
    ⟨x,hx,((an_group w).reversible.toProbeSum.zero (ra_origin w) x).1⟩
  have ne : ¬ SameRow Q n e := fun eq => bad (count_move w (count_one w)
    (data.2.2 e n e x (count_one w) (am_one_live w) (am_rev eq) one nx))
  obtain ⟨p,hp,pn⟩ := count_prime_factor w hn nz ne
  obtain ⟨k,d,m,block⟩ := bx_block_exists w hn nz hp pn
  obtain ⟨hd,nd,_,_,_,_,_,drop⟩ := bx_block_info w block
  obtain ⟨_,nk,pow,hm,pm,dm⟩ := block
  obtain ⟨u,du⟩ := data.1 d hd nd
  rcases sign u (data.2.1 d u hd nd du) with hu|nu
  · have nm := fun mo => pm (cd_zero w hp.1 mo)
    obtain ⟨v,mv⟩ := data.1 m hm nm
    have uv := fac p k d m n u v x hp pow hm pm dm du mv nx
    have nv := (sign v (data.2.1 m v hm nm mv)).resolve_left (fun hv => bad (count_mul w hu hv uv))
    obtain ⟨q,j,b,y,hq,qm,old,nj,by',ny⟩ := ih m hm drop v nm mv nv
    have mn : CountDvd Q e o m n := ⟨d,hd,aq_comm w dm (cd_axis w hm)⟩
    exact ⟨q,j,b,y,hq,cd_trans w qm mn,old,nj,by',ny⟩
  exact ⟨p,k,d,u,hp,pn,pow,nk,du,nu⟩

#print axioms bsp_factor_unit
#print axioms bsp_factor_base
#print axioms bsp_factor_line
#print axioms bsp_factor_pass
#print axioms bsp_factor
#print axioms bsp_prime_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

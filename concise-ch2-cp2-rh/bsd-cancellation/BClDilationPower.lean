import BClDilationBase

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- A divisor pass adds the unit to the two-step balance. Keeping the
    first two readings live at each step also proves that the new reading
    cannot vanish, since a prime cannot divide the unit. -/
theorem bcl_power (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (blank : BUCoeff Q e o A B h p o) (pp : am_mul Q e o p p d)
    (pow : rpow_at Q e o p k a) :
    ∀ b c x y z, am_mul Q e o p a b → am_mul Q e o p b c →
      BODiv Q e o (BUCoeff Q e o A B h) a x →
      BODiv Q e o (BUCoeff Q e o A B h) b y →
      BODiv Q e o (BUCoeff Q e o A B h) c z →
      ¬ SameRow Q x o ∧ ¬ SameRow Q y o ∧
        ∃ u, am_mul Q e o p x u ∧ IntrinsicSum Q u z e := by
  let F := BUCoeff Q e o A B h
  let H := BODiv Q e o F
  have data := (bu_reading w hA hB mask).1
  have out := bo_repeat_data w data
  have one : F e e := bu_start am_refl am_refl
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have rp := cd_axis w hp.1
  have flip := bcl_flip w hA hB mask hp keep blank pp
  refine rpow_induct pow (fun _ i => ∀ b c x y z,
    am_mul Q e o p i b → am_mul Q e o p b c → H i x → H b y → H c z →
    ¬ SameRow Q x o ∧ ¬ SameRow Q y o ∧
      ∃ u, am_mul Q e o p x u ∧ IntrinsicSum Q u z e) ?_ ?_
  · intro _ i _ ie b c x y z pi' pb ix by' cz
    have start : H e e := bo_initial w (cd_self w (count_one w)) one
    have first : H p e := bo_prime_step w data one hp blank (zero e).1
    have ex := out.2.2 e i e x (count_one w) (am_one_live w) (am_rev ie) start ix
    have pj := am_congr w (am_one_right w rp) pi' am_refl (am_rev ie)
    have ey := out.2.2 p b e y hp.1 hp.2.1 pj first by'
    have pc := am_move w pb am_refl (am_rev pj) am_refl
    have hd := count_mul w hp.1 hp.1 pp
    have dc := am_congr w pp pc am_refl am_refl
    obtain ⟨v,cv⟩ := data.1 c (count_mul w hp.1 hp.1 pc) (aq_live w pc hp.2.1 hp.2.1)
    obtain ⟨u,pe,uv⟩ := flip e c e v (count_one w) (am_one_live w)
      (am_move w (am_one_right w (cd_axis w hd)) am_refl am_refl dc) one cv
    have ev := bv_power w data hp (rpow_one w rp) pc first cv cz
    exact ⟨fun xo => am_one_live w (am_trans ex xo),fun yo => am_one_live w (am_trans ey yo),
      u,am_move w pe am_refl ex am_refl,az_rotate w uv (an_swap w ev) (zero e).1⟩
  intro i j l m prev ih ij pl b c x y z pm pb mx by' cz
  obtain ⟨hl,nl⟩ := tally_input w ((multiplicity_power w hp prev p).1 am_refl)
  have hm := count_mul w hp.1 hl pl
  have nm := aq_live w pl hp.2.1 nl
  have hc := count_mul w hp.1 (count_mul w hp.1 hm pm) pb
  have nc := aq_live w pb hp.2.1 (aq_live w pm hp.2.1 nm)
  obtain ⟨a,la⟩ := out.1 l hl nl
  obtain ⟨_,nx,u,pa,uy⟩ := ih m b a x y pl pm la mx by'
  have ny : ¬ SameRow Q y o := fun yo => bp_odd_one w hp
    ⟨a,out.2.1 l a hl nl la,am_move w pa am_refl am_refl ((rc_add_zero w yo).mp uy)⟩
  obtain ⟨s,ms⟩ := data.1 m hm nm
  obtain ⟨t,ct⟩ := data.1 c hc nc
  obtain ⟨v,ps,vt⟩ := flip m c s t hm nm (am_compose w pp pm pb) ms ct
  obtain ⟨r,px,_⟩ := am_total w rp x
  have uv := ag_distrib w (bv_power w data hp prev pl la ms mx) pa ps px
  obtain ⟨j',jj⟩ := grp.reversible.toProbeSum.total j e
  have pow' := rpow_succ (rpow_succ prev ij pl) jj pm
  have yt := bv_power w data hp pow' pb by' ct cz
  exact ⟨nx,ny,r,px,bp_grid w uy vt (zero e).2 uv yt⟩

#print axioms bcl_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

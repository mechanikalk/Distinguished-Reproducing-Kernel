import OPCapEnvelope

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}


/-- A bounded quotient in L=u·x+c gives one cap for all
    possible primes p, all positive lengths and all sources
    sharing the prescribed multiplier. -/
theorem op_cap_long {T : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hv : rc_count Q e o v)
    (nv : ¬ SameRow Q v o) (hT : rc_count Q e o T) :
    ∃ Z, rc_count Q e o Z ∧
      ∀ p k L A i B m b x u c r n, CountPrime Q e o p →
      rpow_at Q e o p k A → IntrinsicSum Q k e L → DivisorRead Q e o A i B →
      (¬ CountDvd Q e o p v) → IntrinsicSum Q m m b → am_mul Q e o v B b →
      OPShareSource Q e o p m v x → rc_count Q e o u → (¬ SameRow Q u o) →
      (¬ SameRow Q r o) → rc_count Q e o r → rc_count Q e o c →
      am_mul Q e o u x n → IntrinsicSum Q n c L → IntrinsicSum Q c r x →
      Within Q e o u T → Within Q e o A Z := by
  obtain ⟨Z,hZ,limit⟩ := op_cap_envelope w two hv nv hT
  refine ⟨Z,hZ,?_⟩
  intro p k L A i B m b x u c r n hp pow ke first pv mm vb src hu nu nr hr hc ux lc cr ut
  obtain ⟨q,j,Y,l,W,g,X',hq,tj,nj,full,scan,hg,ng,ge,gv,px,gx⟩ := src
  have ym := (multiplicity_power_test w hq tj full).mpr
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  obtain ⟨h,hh,he⟩ := (rc_cases hq.1).resolve_left hq.2.1
  obtain ⟨G,hG,gh⟩ := cd_mul w hg hh
  obtain ⟨H,_,gu,_⟩ := rpow_total w (cd_axis w hG) hu
  obtain ⟨H',_,hg'⟩ := cd_mul w (op_period_power_count w hG gu) hG
  obtain ⟨C,_,pc,_⟩ := rpow_total w (cd_axis w hp.1) hc
  obtain ⟨D',_,pr,_⟩ := rpow_total w (cd_axis w hp.1) hr
  obtain ⟨P',_,gp,_⟩ := rpow_total w (cd_axis w hg) hu
  have hd := rc_succ (count_one w) two
  obtain ⟨J,_,du,_⟩ := rpow_total w (cd_axis w hd) hu
  obtain ⟨S,_,pj⟩ := cd_mul w (op_period_power_count w hg gp) (op_period_power_count w hd du)
  obtain ⟨bound,small,other⟩ := op_cap_mixed w two hp pow ke first hq full nj scan hh he
    hg ng ge gv px gx gh hv nv pv vb (cd_add w ym ym mm) nu ux lc cr nr pc pr gu hg' gp du pj
  have hx := rpow_count px
  refine limit p k L A u x X' q h g G H H' C D' P' J S hp pow ke ut hu hx ?_ px hq.1 hh he
    hg (divisor_within w hg nv gv) gh gu hg' (op_period_power_count w hp.1 pc)
    (op_period_power_count w hp.1 pr) ((rpow_add_iff w pc pr cr).mp px) gp du pj bound small other
  obtain ⟨E,te⟩ := (an_group w).reversible.toProbeSum.total T e
  obtain ⟨t,_,tx⟩ := cd_mul w hT hx
  obtain ⟨R,_,ex⟩ := cd_mul w (rc_succ hT te) hx
  have nt := op_within_mul w hx ut (aq_comm w ux (cd_axis w hx)) (aq_comm w tx (cd_axis w hx))
  exact ⟨E,R,te,ex,op_limit_add w nt ⟨r,hr,cr⟩ lc (ad_right w (an_group w) te tx am_one_left ex)⟩

#print axioms op_cap_long
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

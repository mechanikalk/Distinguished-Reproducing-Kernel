import CountReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d t k : X}

/-- Starting at c = 3, each squaring replaces b = c - 1 by b(c + 1).
    Since b is even, the new factor c + 1 contributes another two to u.
    The other factor v is unrestricted. -/
theorem abc_growth (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hk : rc_count Q e o k) :
    ∃ b c u v, rc_count Q e o b ∧ (¬ SameRow Q b o) ∧ IntrinsicSum Q e b c ∧
      rc_count Q e o u ∧ rc_count Q e o v ∧ am_mul Q e o u v b ∧ Within Q e o k u ∧
      (∀ p, CountPrime Q e o p → CountDvd Q e o p u → CountDvd Q e o p d) ∧
      (∀ p, CountPrime Q e o p → CountDvd Q e o p c → CountDvd Q e o p t) := by
  let S := fun a => ∃ b c u v, CountDvd Q e o d b ∧
    rc_count Q e o b ∧ (¬ SameRow Q b o) ∧ IntrinsicSum Q e b c ∧
    rc_count Q e o u ∧ rc_count Q e o v ∧ am_mul Q e o u v b ∧ Within Q e o a u ∧
    (∀ p, CountPrime Q e o p → CountDvd Q e o p u → CountDvd Q e o p d) ∧
    (∀ p, CountPrime Q e o p → CountDvd Q e o p c → CountDvd Q e o p t)
  have g := an_group w
  have plus := g.reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have start : ∀ a, SameRow Q a o → S a := by
    intro a ao
    have od := (g.reversible.toProbeSum.zero (ra_origin w) d).1
    exact ⟨d,t,d,e,cd_self w hd,hd,roc_live w (count_one w) two,an_swap w three,
      hd,count_one w,am_one_right w (cd_axis w hd),
      ⟨d,hd,(ag_rows w (am_rev ao) am_refl am_refl).mp od⟩,
      fun _ _ h => h,fun _ _ h => h⟩
  have step : ∀ a j, rc_count Q e o a → S a → IntrinsicSum Q a e j → S j := by
    rintro a j _ ⟨b,c,u,v,db,hb,nb,eb,hu,hv,uv,⟨i,hi,ai⟩,su,sc⟩ aj
    have hc := count_add w (count_one w) hb eb
    obtain ⟨l,ce⟩ := plus c e
    have hl := rc_succ hc ce
    obtain ⟨B,hB,bl⟩ := cd_mul w hb hl
    obtain ⟨C,_,cc⟩ := cd_mul w hc hc
    obtain ⟨q,_,bc⟩ := cd_mul w hb hc
    have qb := ag_distrib w ce bc (am_one_right w (cd_axis w hb)) bl
    have cq := ad_right w g eb am_one_left bc cc
    have eB := az_rotate w eb (an_swap w qb) cq
    have bd := az_rotate w (an_swap w eb) two ce
    obtain ⟨n,hn,dn⟩ := cd_add w db (cd_self w hd) bd
    obtain ⟨U,hU,ud⟩ := cd_mul w hu hd
    obtain ⟨V,hV,vn⟩ := cd_mul w hv hn
    have UV := aq_quad w uv dn ud vn bl
    have nu : ¬ SameRow Q u o := fun uo => nb ((am_zero w uv).mpr (.inl uo))
    obtain ⟨r,hr,ru⟩ := (rc_cases hu).resolve_left nu
    obtain ⟨s,ir⟩ := plus i r
    have ue := am_one_right w (cd_axis w hu)
    have uu := ag_distrib w two ue ue ud
    have js := raq_medial w ai (an_swap w ru) aj ir uu
    refine ⟨B,C,U,V,cd_trans w db ⟨l,hl,bl⟩,hB,aq_live w bl nb (roc_live w hc ce),
      eB,hU,hV,UV,⟨s,count_add w hi hr ir,js⟩,?_,?_⟩
    · intro p hp pU
      exact (count_euclid w hp hu hd ud pU).elim (su p hp) (fun h => h)
    intro p hp pC
    exact (count_euclid w hp hc hc cc pC).elim (sc p hp) (sc p hp)
  obtain ⟨b,c,u,v,_,data⟩ := rc_induct hk S start step
  exact ⟨b,c,u,v,data⟩

#print axioms abc_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

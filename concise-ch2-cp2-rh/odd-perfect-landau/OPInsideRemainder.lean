import OPInsidePart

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

variable {G : X → X → Prop} {L W : X}

/-- A prime in the quotient by the common divisor has lost
    multiplicity in the second reading. -/
theorem op_inside_remainder (w : rw_marked Q e o f M D P)
    (nu : ¬ SameRow Q u o) (gcd : CountGCD Q e o u W a)
    (hb : rc_count Q e o b) (ab : am_mul Q e o a b u)
    (hr : CountPrime Q e o r) (rb : CountDvd Q e o r b) : ¬ OPPrimePart Q e o r u W := by
  intro pass
  have na : ¬ SameRow Q a o := fun ao => nu ((am_zero w ab).mpr (.inl ao))
  have nb : ¬ SameRow Q b o := fun bo => nu ((am_zero w ab).mpr (.inr bo))
  obtain ⟨i,ta⟩ := tally_exists w (hit_weight w r) gcd.1 na
  obtain ⟨j,tb⟩ := tally_exists w (hit_weight w r) hb nb
  obtain ⟨k,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  obtain ⟨v,rk,vu⟩ := (multiplicity_greatest w hr (tally_product w ta tb ab ij)).1
  have va := count_greatest w gcd (op_period_power_count w hr.1 rk) vu (pass k v rk vu)
  exact read_no_back w ⟨j,tally_output w (hit_weight w r) tb,(multiplicity_support w hr tb).mp rb,ij⟩
    ((multiplicity_power_test w hr ta rk).mp va)

/-- Every prime remaining after the common divisor is removed
    identifies a whole row. Each whole row in the window survives. -/
theorem op_inside_quotient (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e h)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (mm : am_mul Q e o m m L)
    (run : OPGridRun Q e o (OPGridDist Q e o m) L G W)
    (hW : rc_count Q e o W) (nW : ¬ SameRow Q W o)
    (prod : OPBatch Q e o d o k u) (km : Within Q e o k m) (dk : am_mul Q e o d k x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (tn : am_mul Q e o t n s) (gl : am_mul Q e o h L g) (sg : Within Q e o s g)
    (gcd : CountGCD Q e o u W p) (hq : rc_count Q e o q) (pq : am_mul Q e o p q u)
    (hr : CountPrime Q e o r) :
    (CountDvd Q e o r q ↔ ∃ j b c v, OPResidueBand Q e o k j ∧ am_mul Q e o d j b ∧
      Within Q e o m b ∧ am_mul Q e o b b c ∧ IntrinsicSum Q c e v ∧ CountPrime Q e o v ∧
      SameRow Q v r) ∧ (CountDvd Q e o r q → ¬ CountDvd Q e o r W) := by
  have hd := rc_succ (count_one w) two
  have nu := (op_batch_live w hd (rc_null am_refl) prod).2.2
  have forward := fun rq => op_inside_part w two three four five hm nm mm run hW nW prod km dk xx ae tn gl sg hr
    (op_inside_remainder w nu gcd hq pq hr rq)
  have absent : ∀ j b c v, OPResidueBand Q e o k j → am_mul Q e o d j b →
      Within Q e o m b → am_mul Q e o b b c → IntrinsicSum Q c e v → CountPrime Q e o v →
      SameRow Q v r → ¬ CountDvd Q e o r W :=
    fun _ _ _ _ band dj mb bb ce hv vr rw =>
      op_inside_miss w hm mm (count_mul w hd band.1 dj) mb bb ce hv run
        (cd_move w rw (am_rev vr) am_refl)
  refine ⟨⟨forward,?_⟩,?_⟩
  · rintro ⟨j,b,c,v,band,dj,mb,bb,ce,hv,vr⟩
    have vu := op_batch_include w hd (rc_null am_refl) prod band dj
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) b).1 bb ce
    exact (count_euclid w hr gcd.1 hq pq (cd_move w vu vr am_refl)).resolve_left
      (fun rp => absent j b c v band dj mb bb ce hv vr (cd_trans w rp gcd.2.2.1))
  intro rq
  obtain ⟨j,b,c,v,band,dj,mb,bb,ce,hv,vr⟩ := forward rq
  exact absent j b c v band dj mb bb ce hv vr

#print axioms op_inside_remainder
#print axioms op_inside_quotient
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

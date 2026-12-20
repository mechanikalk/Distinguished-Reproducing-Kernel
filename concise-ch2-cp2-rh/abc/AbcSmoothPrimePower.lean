import AbcSmooth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p y : X}

/-- With only one possible prime divisor, removing its greatest
    power leaves the unit. Splitting the positive exponent by parity
    gives an odd power or the square of a positive power. -/
theorem abc_smooth_prime_power (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (support : AbcSmooth Q e o p y) :
    SameRow Q y e ∨
      (∃ i t j, rc_count Q e o i ∧ IntrinsicSum Q i i t ∧ IntrinsicSum Q t e j ∧
        rpow_at Q e o p j y) ∨
      ∃ i x, rc_count Q e o i ∧ (¬ SameRow Q i o) ∧
        rpow_at Q e o p i x ∧ am_mul Q e o x x y := by
  rcases hs_row_cases w y e with ye|ne
  · exact .inl ye
  obtain ⟨hy,ny,all⟩ := support
  have supported {a : X} (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
      (ae : ¬ SameRow Q a e) (ay : CountDvd Q e o a y) : CountDvd Q e o p a := by
    obtain ⟨q,hq,qa⟩ := count_prime_factor w ha na ae
    have pq := abc_prime_equal w hp hq (all q hq (cd_trans w qa ay))
    exact cd_move w qa (am_rev pq) am_refl
  obtain ⟨l,j,x,u,z,hl,lj,_,pl,px,hz,nz,uz,miss,_⟩ :=
    abc_occurrence_strip w hy ny hp (supported hy ny ne (cd_self w hy))
  have pj := rpow_succ pl lj px
  have zy : CountDvd Q e o z y :=
    ⟨u,abc_power_count w hp.1 pj,aq_comm w uz (cd_axis w hz)⟩
  have ze := (hs_row_cases w z e).resolve_right (fun diff => miss (supported hz nz diff zy))
  have uy := am_congr w (am_one_right w (rpow_axis w pj)) uz am_refl (am_rev ze)
  have py := rpow_move w pj am_refl am_refl uy
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  have parity : ∃ i, rc_count Q e o i ∧ (IntrinsicSum Q i i l ∨
      ∃ t, IntrinsicSum Q i i t ∧ IntrinsicSum Q t e l) := by
    refine rc_induct hl (fun a => ∃ i, rc_count Q e o i ∧ (IntrinsicSum Q i i a ∨
      ∃ t, IntrinsicSum Q i i t ∧ IntrinsicSum Q t e a)) ?_ ?_
    · intro a ao
      exact ⟨o,rc_null am_refl,.inl ((rc_add_zero w am_refl).mpr (am_rev ao))⟩
    rintro a b _ ⟨i,hi,ii|⟨t,ii,ta⟩⟩ ab
    · exact ⟨i,hi,.inr ⟨a,ii,ab⟩⟩
    obtain ⟨k,ik⟩ := plus i e
    exact ⟨k,rc_succ hi ik,.inl (raq_medial w ii two ik ik (az_rotate w ta two ab))⟩
  rcases parity with ⟨i,hi,ii|⟨t,ii,tl⟩⟩
  · exact .inr (.inl ⟨i,l,j,hi,ii,lj,py⟩)
  obtain ⟨k,ik⟩ := plus i e
  have kk := raq_medial w ii two ik ik (az_rotate w tl two lj)
  obtain ⟨a,pa,_⟩ := abc_power w hp.1 hp.2.1 (rc_succ hi ik)
  exact .inr (.inr ⟨k,a,rc_succ hi ik,roc_live w hi ik,pa,(rpow_add_iff w pa pa kk).mp py⟩)

#print axioms abc_smooth_prime_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

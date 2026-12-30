import BBPass
import BBFactor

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- A divisor missed by p can see none of the added copies of p. -/
theorem bb_strip (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k d)
    (hi : rc_count Q e o i) (pi' : ¬ CountDvd Q e o p i)
    (hm : rc_count Q e o m) (dm : am_mul Q e o d m n)
    (div : CountDvd Q e o i n) : CountDvd Q e o i m := by
  refine rpow_induct pow (fun _ b => ∀ n, am_mul Q e o b m n →
    CountDvd Q e o i n → CountDvd Q e o i m) ?_ ?_ n dm div
  · intro _ b _ be n bm hit
    exact cd_move w hit am_refl (am_congr w bm am_one_left be am_refl)
  rintro _ _ a b old ih _ pa n bm ⟨j,hj,ij⟩
  have ha := (tally_input w ((multiplicity_power w hp old p).1 am_refl)).1
  obtain ⟨x,hx,ax⟩ := cd_mul w ha hm
  have px := bhc_assoc w pa ax bm
  obtain ⟨r,hr,pr⟩ := (count_euclid w hp hi hj ij ⟨x,hx,px⟩).resolve_left pi'
  obtain ⟨s,_,ir⟩ := cd_mul w hi hr
  have sx := (am_cancel w hp.2.1 (packet_commute w ir pr ij) px).mpr am_refl
  exact ih x ax ⟨r,hr,am_move w ir am_refl am_refl sx⟩

theorem bb_lift_term (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k d)
    (zero : ∀ i x, CountDvd Q e o p i → F i x → SameRow Q x o)
    (hm : rc_count Q e o m) (dm : am_mul Q e o d m n) (nn : ¬ SameRow Q n o)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (left : BLTerm Q e o (fun a z => ∃ t, am_mul Q e o d a t ∧ G t z) F i m u)
    (right : BLTerm Q e o G F i n v) : SameRow Q u v := by
  obtain ⟨a,b,ia,hit,ab⟩ := left
  obtain ⟨c,r,ic,read,cr⟩ := right
  have ac := data.2.2 i i a c hi ni am_refl ia ic
  rcases cd_decide w hp.1 hi with div|miss
  · exact am_trans ((am_zero w ab).mpr (.inl (zero i a div ia)))
      (am_rev ((am_zero w cr).mpr (.inl (zero i c div ic))))
  have hn := count_mul w (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1 hm dm
  refine am_congr w ab cr ac ((bk_column w out hn nn).2.2 i i b r hi ni am_refl ?_ read)
  rcases hit with ⟨j,hj,ij,t,dj,gt⟩|⟨no,bo⟩
  · exact .inl ⟨t,count_mul w (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1 hj dj,
      packet_commute w dj ij dm,gt⟩
  exact .inr ⟨fun div => no (bb_strip w hp pow hi miss hm dm div),bo⟩

/-- With p omitted in one factor, a shift of the other input moves
    through the scan without altering a single retained product. -/
theorem bb_lift (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k d)
    (zero : ∀ i x, CountDvd Q e o p i → F i x → SameRow Q x o)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (dm : am_mul Q e o d m n)
    (left : BBFold Q e o F (fun a z => ∃ t, am_mul Q e o d a t ∧ G t z) m u)
    (right : BBFold Q e o F G n v) : SameRow Q u v := by
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  have hn := count_mul w hd hm dm
  have nn := aq_live w dm nd nm
  have mn := divisor_within w hm nn ⟨d,hd,aq_comm w dm (cd_axis w hm)⟩
  have col := bb_pass_data w out hd nd
  obtain ⟨x,first⟩ := bb_supply w col data hm nm
  obtain ⟨y,last⟩ := bb_supply w out data hn nn
  obtain ⟨z,pad⟩ := bo_exists w (bl_cols w col data hm nm) (rc_null am_refl) hn
  have zx := bb_pad w col data first hm nm mn pad
  have zy := bo_forward w (bl_cols w out data hn nn)
    (fun _ _ _ hi ni => bb_lift_term w data out hp pow zero hm dm nn hi ni) pad last
  exact am_trans (bb_flip w col data hm nm first left) (am_trans (am_rev zx)
    (am_trans zy (am_rev (bb_flip w out data hn nn last right))))

#print axioms bb_strip
#print axioms bb_lift_term
#print axioms bb_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

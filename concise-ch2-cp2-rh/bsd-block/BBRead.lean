import BBLift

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

/-- The reading at all multiples of d whose cofactor is missed by p.
    The unit fixes r, even if the reading at d is zero. -/
def BBBlock (Q : X → X → Prop) (e o p d r : X) (G : X → X → Prop) : Prop :=
  ∀ m n y z, rc_count Q e o m → ¬ CountDvd Q e o p m → am_mul Q e o d m n →
    G m y → G n z → am_mul Q e o r y z

theorem bb_unit (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hd : rc_count Q e o d) (unit : G e e)
    (block : BBBlock Q e o p d r G) (dx : G d x) : SameRow Q x r := by
  have pe : ¬ CountDvd Q e o p e := by
    rintro ⟨_,hy,py⟩
    exact hp.2.2.1 (factor_one w hp.1 hy py).1
  have re := block e d e x (count_one w) pe (am_one_right w (cd_axis w hd)) unit dx
  exact am_congr w re (am_one_right w (ad_axis w re)) am_refl am_refl

theorem bb_read (w : rw_marked Q e o f M D P)
    (data : BOData Q e o H) (unit : H e e) (out : BOData Q e o G)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k d)
    (zero : ∀ i x, CountDvd Q e o p i → H i x → SameRow Q x o)
    (base : ∀ m u, rc_count Q e o m → ¬ CountDvd Q e o p m →
      BBFold Q e o H G m u → SameRow Q u m)
    (rr : Aligned Q e r)
    (rule : ∀ m n v, rc_count Q e o m → ¬ CountDvd Q e o p m →
      am_mul Q e o d m n → BBFold Q e o H G n v → am_mul Q e o r m v) :
    BBBlock Q e o p d r G := by
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  intro m n y z hm pm dm my nz
  refine bb_cancel w data unit out (bb_pass_data w out hd nd) hp rr ?_ hm pm my ⟨n,dm,nz⟩
  intro i u v hi pi' left right
  have ni := fun io => pi' (cd_zero w hp.1 io)
  obtain ⟨b,hb,di⟩ := cd_mul w hd hi
  obtain ⟨t,fold⟩ := bb_supply w data out hb (aq_live w di nd ni)
  have vt := bb_lift w data out hp pow zero hi ni di right fold
  exact am_move w (rule i b t hi pi' di fold) am_refl (am_rev (base i u hi pi' left)) (am_rev vt)

theorem bb_omitted (w : rw_marked Q e o f M D P)
    (law : BULaw Q e o (BULocal Q e o A B h))
    (hp : CountPrime Q e o p) (div : CountDvd Q e o p h)
    (pow : rpow_at Q e o p k d) :
    BBBlock Q e o p d d (BLWeight Q e o (BUCoeff Q e o A B h)) := by
  have data := bu_data w law
  have unit : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have ret := bl_reproduce w data unit
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  refine bb_read w data unit (bl_data w data) hp pow
    (fun _ _ => bu_omit w law hp div)
    (fun i t hi pi' => ret i t hi (fun io => pi' (cd_zero w hp.1 io))) (cd_axis w hd) ?_
  intro m n v hm pm dm fold
  have nm := fun mo => pm (cd_zero w hp.1 mo)
  exact am_move w dm am_refl am_refl
    (am_rev (ret n v (count_mul w hd hm dm) (aq_live w dm nd nm) fold))

#print axioms BBBlock
#print axioms bb_unit
#print axioms bb_read
#print axioms bb_omitted
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

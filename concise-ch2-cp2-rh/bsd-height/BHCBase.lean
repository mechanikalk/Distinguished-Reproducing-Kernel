import BHForm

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

variable {g h A B C E F G H J L N R S T U V W Y Z : X}

theorem bhc_assoc (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b x) (bc : am_mul Q e o b c y)
    (xc : am_mul Q e o x c z) : am_mul Q e o a y z := by
  obtain ⟨_,ay,_⟩ := am_total w (ad_axis w ab) y
  exact am_move w ay am_refl am_refl (am_rev (am_assoc w ab bc xc ay))

theorem bhc_prime (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q)
    (div : CountDvd Q e o p q) : SameRow Q p q := by
  obtain ⟨a,ha,pa⟩ := div
  have ae := (hq.2.2.2 p a hp.1 ha pa).resolve_left hp.2.2.1
  exact am_congr w (am_one_right w (cd_axis w hp.1)) pa am_refl (am_rev ae)

theorem bhc_square (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ha : rc_count Q e o a)
    (aa : am_mul Q e o a a A) : CountDvd Q e o p A ↔ CountDvd Q e o p a := by
  constructor
  · intro div
    exact (count_euclid w hp ha ha aa div).elim (fun h => h) (fun h => h)
  exact fun div => cd_trans w div ⟨a,ha,aa⟩

/-- A divisor of the gap divides either endpoint exactly when it
    divides the other. Both orders of the count comparison are allowed. -/
theorem bhc_gap (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (hp : rc_count Q e o p)
    (gap : BHGap Q e o a b N) (div : CountDvd Q e o p N) :
    CountDvd Q e o p a ↔ CountDvd Q e o p b := by
  rcases gap.2 with ab|ba
  · exact ⟨fun h => cd_add w h div ab,fun h => cd_diff w hp ha div h (an_swap w ab)⟩
  exact ⟨fun h => cd_diff w hp hb div h (an_swap w ba),fun h => cd_add w h div ba⟩

theorem bhc_gap_dvd (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (gap : BHGap Q e o a b N)
    (pa : CountDvd Q e o p a) (pb : CountDvd Q e o p b) : CountDvd Q e o p N := by
  rcases gap.2 with ab|ba
  · exact cd_diff w hp gap.1 pa pb ab
  exact cd_diff w hp gap.1 pb pa ba

theorem bhc_signed (div : CountDvd Q e o p a) : BPEven Q e o p a := by
  obtain ⟨c,hc,pc⟩ := div
  exact ⟨c,.inl hc,pc⟩

/-- Even for a signed quotient, squaring produces a counting quotient. -/
theorem bhc_lift (w : rw_marked Q e o f M D P)
    (pp : am_mul Q e o p p j) (aa : am_mul Q e o a a A)
    (div : BPEven Q e o p a) : CountDvd Q e o j A := by
  obtain ⟨u,hu,pu⟩ := div
  obtain ⟨z,uu,_⟩ := am_total w (am_star_axis w (whole_real w hu)) u
  exact ⟨z,whole_square w hu uu,aq_quad w pu pu pp uu aa⟩

theorem bhc_unscale (w : rw_marked Q e o f M D P)
    (np : ¬ SameRow Q p o) (ha : rc_count Q e o a)
    (pa : am_mul Q e o p a x) (pb : am_mul Q e o p b y)
    (div : CountDvd Q e o x y) : CountDvd Q e o a b := by
  obtain ⟨c,hc,xc⟩ := div
  obtain ⟨z,_,ac⟩ := cd_mul w ha hc
  have zb := (am_cancel w np (bhc_assoc w pa ac xc) pb).mpr am_refl
  exact ⟨c,hc,am_move w ac am_refl am_refl zb⟩

#print axioms bhc_assoc
#print axioms bhc_prime
#print axioms bhc_square
#print axioms bhc_gap
#print axioms bhc_gap_dvd
#print axioms bhc_signed
#print axioms bhc_lift
#print axioms bhc_unscale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

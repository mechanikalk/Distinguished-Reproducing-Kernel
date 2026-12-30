import AbcOccurrencePrincipal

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

/-- The greatest common divisor of the occurrence contributions
    after removing the repeated part. -/
def AbcOccurrenceFactor (Q : X → X → Prop) (e o n r h : X) : Prop :=
  rc_count Q e o h ∧ ∀ d, rc_count Q e o d →
    (CountDvd Q e o d h ↔ ∀ p j x y, CountPrime Q e o p → CountMultiplicity Q e o p n j →
      rc_count Q e o x → am_mul Q e o p x r → am_mul Q e o j x y → CountDvd Q e o d y)

/-- The same prime contributes j(r/p) to the normalized reading
    and j(n/p) to the original one. Their exact ratio is u. -/
theorem abc_occurrence_factor (w : rw_marked Q e o f M D P)
    (rad : AbcRadical Q e o n r)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o) (ru : am_mul Q e o r u n)
    (move : AbcOccurrenceMotion Q e o n g)
    (gen : ∀ d, rc_count Q e o d → (AbcOccurrenceMotion Q e o n d ↔ CountDvd Q e o g d))
    (hh : rc_count Q e o h) (uh : am_mul Q e o u h g) : AbcOccurrenceFactor Q e o n r h := by
  have product {p x t : X} (hp : CountPrime Q e o p) (px : am_mul Q e o p x r) (ux : am_mul Q e o u x t) :
      am_mul Q e o p t n := by
    obtain ⟨a,_,up⟩ := cd_mul w hu hp.1
    exact az_exchange w up (aq_comm w up (cd_axis w hp.1)) px ux (aq_comm w ru (cd_axis w hu))
  refine ⟨hh,?_⟩
  intro d hd
  obtain ⟨a,ha,ud⟩ := cd_mul w hu hd
  constructor
  · intro dh p j x y hp jm hx px jx
    have hj := tally_output w (hit_weight w p) jm
    obtain ⟨t,ht,ux⟩ := cd_mul w hu hx
    obtain ⟨b,hb,uy⟩ := cd_mul w hu (count_mul w hj hx jx)
    obtain ⟨i,_,uj⟩ := cd_mul w hu hj
    have jt := az_exchange w uj (aq_comm w uj (cd_axis w hj)) jx ux uy
    have gb := (gen b hb).mp ⟨hb,fun _ _ step _ _ => step b ⟨p,j,t,hp,jm,ht,product hp px ux,jt⟩⟩
    exact cd_trans w dh (abc_dvd_cancel w nu uh uy gb hh)
  intro all
  refine abc_dvd_cancel w nu ud uh (move.2 (CountDvd Q e o a)
    (cd_zero w ha am_refl) ?_ ?_ ?_) hd
  · rintro b ⟨p,j,t,hp,jm,ht,pt,jt⟩
    obtain ⟨x,hx,px⟩ := (rad.2 r rad.1).mp (cd_self w rad.1) p hp.1 hp.2.1
      ((count_image_prime w hp.1 hp.2.1).mp hp) ⟨t,ht,pt⟩
    obtain ⟨T,_,uT⟩ := cd_mul w hu hx
    have ux := am_move w uT am_refl am_refl ((am_cancel w hp.2.1 (product hp px uT) pt).mpr am_refl)
    have hj := tally_output w (hit_weight w p) jm
    obtain ⟨y,_,jx⟩ := cd_mul w hj hx
    obtain ⟨i,_,ju⟩ := cd_mul w hj hu
    have uy := az_exchange w ju (aq_comm w ju (cd_axis w hu)) ux jx jt
    exact abc_dvd_product w (cd_self w hu) (all p j x y hp jm hx px jx) ud uy
  · exact fun _ _ _ ai ah hj ij => cd_diff w ha hj ai ah ij
  exact fun _ _ _ ai hj ij => cd_trans w ai ⟨_,hj,ij⟩

theorem abc_occurrence_factor_unique (w : rw_marked Q e o f M D P)
    (left : AbcOccurrenceFactor Q e o n r h) (right : AbcOccurrenceFactor Q e o n r g) :
    SameRow Q h g :=
  cd_antisymm w ((right.2 h left.1).mpr ((left.2 h left.1).mp (cd_self w left.1)))
    ((left.2 g right.1).mpr ((right.2 g right.1).mp (cd_self w right.1)))

#print axioms AbcOccurrenceFactor
#print axioms abc_occurrence_factor
#print axioms abc_occurrence_factor_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

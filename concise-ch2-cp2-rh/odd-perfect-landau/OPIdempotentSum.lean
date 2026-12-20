import OPIdempotentPower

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

/-- Multiplying complete blocks preserves the square relation
    at the predecessor of r. No return of x modulo r is needed. -/
theorem op_idempotent_sum (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (hl : rc_count Q e o l) (le : IntrinsicSum Q l e r)
    (read : DivisorRead Q e o x c s) (sa : CountDvd Q e o s a)
    (xx : am_mul Q e o x x z) : CongruentCount Q e o l z x := by
  have nl : ¬ SameRow Q l o := fun lo =>
    hr.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
  refine row_count_descent w (fun t => ∀ i b v, DivisorRead Q e o t i b →
    CountDvd Q e o b a → am_mul Q e o t t v → CongruentCount Q e o l v t)
    ?_ (count_read_counts w read.2).1 c s z read sa xx
  intro t ht ih i b v scan ba tt
  rcases hs_row_cases w t e with te|ne
  · exact residue_of_row w hl nl (count_mul w ht ht tt) (am_congr w tt am_one_left te am_refl)
  obtain ⟨q,hq,qt⟩ := count_prime_factor w ht scan.1 ne
  obtain ⟨j,y,m,h,g,n,u,_,full,ym,free,power,base,_,gu⟩ := op_split_read w hq scan
  obtain ⟨hm,_,hu⟩ := count_read_counts w base.2
  obtain ⟨hy,_,hg⟩ := count_read_counts w power.2
  have ye : ¬ SameRow Q y e := fun eq =>
    free (cd_move w qt am_refl (am_congr w ym am_one_left eq am_refl))
  have ga := cd_trans w (show CountDvd Q e o g b from ⟨u,hu,gu⟩) ba
  have ua := cd_trans w (show CountDvd Q e o u b from ⟨g,hg,aq_comm w gu (cd_axis w hu)⟩) ba
  obtain ⟨p,_,yy⟩ := cd_mul w hy hy
  obtain ⟨d,_,mm⟩ := cd_mul w hm hm
  have left := op_idempotent_power w hr pow hl le hq full power ga yy
  have right := ih m hm (cd_drop w hm hy scan.1 (aq_comm w ym (cd_axis w hm)) ye) n u d base ua mm
  exact residue_mul w hl nl left right (aq_quad w ym ym yy mm tt) ym

#print axioms op_idempotent_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

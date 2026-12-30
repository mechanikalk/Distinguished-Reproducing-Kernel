import OPQuinGap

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

/-- The factor x²−x+1 misses three when x returns to one
    modulo three. Its common factors with x+1 divide three. -/
theorem op_quin_miss (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hx : rc_count Q e o x) (xe : CongruentCount Q e o t x e)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e g)
    (cx : IntrinsicSum Q c x g) (xn : IntrinsicSum Q x e n) (hc : rc_count Q e o c) :
    (¬ CountDvd Q e o t c) ∧ CountCoprime Q e o n c := by
  have one := count_one w
  have ht := count_prime_three w two three
  have tc : ¬ CountDvd Q e o t c := by
    obtain ⟨v,ce⟩ := (an_group w).reversible.toProbeSum.total c e
    have gv := residue_add w ht.1 ht.2.1 (residue_of_row w ht.1 ht.2.1 hc am_refl) xe cx ce
    have ac := op_residue_back w ht.1 ht.2.1 (count_mul w hx hx xx) hc ae ce gv
    have unit := residue_trans w ht.1 (residue_symm ac) (residue_mul w ht.1 ht.2.1 xe xe xx am_one_left)
    intro hit
    obtain ⟨k,hk,tk⟩ := residue_dvd_transport w ht.1 unit hit
    exact ht.2.2.1 (factor_one w ht.1 hk tk).1
  have same {p : X} (hp : CountPrime Q e o p) (pc : CountDvd Q e o p c) :
      CongruentCount Q e o p x g := by
    obtain ⟨k,hk,pk⟩ := pc
    exact residue_add_multiple w hx hp.1 hp.2.1 hk pk (an_swap w cx)
  refine ⟨tc,?_⟩
  intro r hr rn rc
  refine (hs_row_cases w r e).resolve_right fun ne => ?_
  have nr : ¬ SameRow Q r o := by
    obtain ⟨k,_,rk⟩ := rn
    exact fun ro => roc_live w hx xn ((am_zero w rk).mpr (.inl ro))
  obtain ⟨p,hp,pr⟩ := count_prime_factor w hr nr ne
  have pn := cd_trans w pr rn
  have pc := cd_trans w pr rc
  have au := op_negate_mul w hp hx hx xn xn pn pn xx
  have xd := residue_trans w hp.1 (same hp pc) (residue_add_right w hp.1 hp.2.1 au one ae two)
  obtain ⟨k,hk,pk⟩ := residue_dvd_transport w hp.1 (residue_add_right w hp.1 hp.2.1 xd one xn three) pn
  have ke := (ht.2.2.2 p k hp.1 hk pk).resolve_left hp.2.2.1
  exact tc (cd_move w pc (am_rev (am_congr w pk (am_one_right w (cd_axis w hp.1)) am_refl ke)) am_refl)

#print axioms op_quin_miss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

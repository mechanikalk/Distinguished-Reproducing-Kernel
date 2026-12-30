import OPCycleSource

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

/-- Every prime below seven is excluded by the second scan. -/
theorem op_cycle_seven (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e g)
    (six : IntrinsicSum Q t t i) (seven : IntrinsicSum Q i e y)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (second : DivisorRead Q e o x j u)
    (ua : SameRow Q u a) (ox : ¬ CountDvd Q e o d x)
    (hp : CountPrime Q e o p) (pe : IntrinsicSum Q p e q)
    (xx : IntrinsicSum Q x x q) : Within Q e o y r := by
  have law := an_group w
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have ne : ¬ SameRow Q x e := by
    intro xe
    exact hp.2.2.1 (rc_injective w pe two (law.single ((ag_rows w xe xe am_refl).mp xx) two))
  have pu := rpow_move w pow am_refl am_refl (am_rev ua)
  obtain ⟨nt,ng⟩ := op_donor_small w two three four five hr pu second ox ne
  have td := az_rotate w four two five
  obtain ⟨b,hb,gb⟩ := (op_odd_prime_gap w two three td hr odd).2.resolve_left nt
  have nb : ¬ SameRow Q b o := fun bo => ng (am_rev ((rc_add_zero w bo).mp gb))
  obtain ⟨c,hc,ce⟩ := (rc_cases hb).resolve_left nb
  have ge := bezout_translate w three td six
  have ic := bezout_translate w (an_swap w ce) ge gb
  have nc : ¬ SameRow Q c o := by
    intro co
    exact odd ⟨t,ht,am_move w ((ri_double w two).mpr six) am_refl am_refl ((rc_add_zero w co).mp ic)⟩
  obtain ⟨v,hv,ve⟩ := (rc_cases hc).resolve_left nc
  exact ⟨v,hv,bezout_translate w (an_swap w ve) seven ic⟩

#print axioms op_cycle_seven
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

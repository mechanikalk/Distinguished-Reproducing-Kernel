import OPOffImage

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

/-- Making y a multiple of the original norm p makes the new norm
    coprime to p. At each preserved modulus, any hit would divide
    both norms. The omitted moduli contain the nonunit factor p. -/
theorem op_off_read (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e p)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y b) (be : IntrinsicSum Q b e n)
    (py : CountDvd Q e o p y)
    (same : ∀ r, rc_count Q e o r → (¬ SameRow Q r o) → Within Q e o r m →
      (¬ CountDvd Q e o p r) → CongruentCount Q e o r x y) :
    CountCoprime Q e o p n ∧
      ∀ r, rc_count Q e o r → Within Q e o r m → CountDvd Q e o r n → SameRow Q r e := by
  have hp := rc_succ (count_mul w hx hx xx) ae
  have pe : ¬ SameRow Q p e := fun eq => aq_live w xx nx nx
    (rc_injective w ae ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 eq)
  have pb := cd_trans w py (show CountDvd Q e o y b from ⟨y,hy,yy⟩)
  have cop : CountCoprime Q e o p n := by
    intro d hd dp dn
    obtain ⟨k,hk,dk⟩ := cd_diff w hd (count_one w) (cd_trans w dp pb) dn be
    exact (factor_one w hd hk dk).1
  refine ⟨cop,?_⟩
  intro r hr rm rn
  have nr : ¬ SameRow Q r o := by
    obtain ⟨_,_,prod⟩ := rn
    exact fun ro => roc_live w (count_mul w hy hy yy) be ((am_zero w prod).mpr (.inl ro))
  have miss : ¬ CountDvd Q e o p r :=
    fun pr => pe (cop p hp (cd_self w hp) (cd_trans w pr rn))
  have xy := same r hr nr rm miss
  have pn := residue_add_right w hr nr (residue_mul w hr nr xy xy xx yy) (count_one w) ae be
  exact cop r hr (residue_dvd_transport w hr (residue_symm pn) rn) rn

/-- Once the preserved range reaches p, any intermediate generator
    divides y and hence x. Dividing x² and p forces it to be the unit. -/
theorem op_off_back (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e p)
    (py : CountDvd Q e o p y)
    (same : ∀ r, rc_count Q e o r → (¬ SameRow Q r o) → Within Q e o r p →
      (¬ CountDvd Q e o p r) → CongruentCount Q e o r x y) :
    CountCover Q e o p := by
  have ha := count_mul w hx hx xx
  have hp := rc_succ ha ae
  have np := roc_live w ha ae
  have pe : ¬ SameRow Q p e := fun eq => aq_live w xx nx nx
    (rc_injective w ae ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 eq)
  refine ⟨count_image_inside w hp,fun top => pe ((count_image_top w hp).mp top),?_⟩
  intro r hr sub
  rcases cd_decide w hp hr with pr|miss
  · exact .inl ((count_image_order w hr).mp pr)
  have rp := (count_image_order w hp).mpr sub
  have nr : ¬ SameRow Q r o := fun ro => miss (cd_zero w hp ro)
  have xy := same r hr nr (divisor_within w hr np rp) miss
  have rx := residue_dvd_transport w hr (residue_symm xy) (cd_trans w rp py)
  obtain ⟨k,hk,rk⟩ := cd_diff w hr (count_one w) (cd_trans w rx ⟨x,hx,xx⟩) rp ae
  exact .inr ((count_image_top w hr).mpr (factor_one w hr hk rk).1)

#print axioms op_off_read
#print axioms op_off_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

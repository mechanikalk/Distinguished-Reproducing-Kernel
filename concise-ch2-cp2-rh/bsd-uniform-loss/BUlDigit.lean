import BUlRoot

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- The nonoverlapping exponent intervals are (q*i, q*(i+1)].
    A surviving position anywhere in one interval recovers i+1. -/
theorem bul_digit (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hq : rc_count Q e o q)
    (ij : IntrinsicSum Q i e j) (pj : rpow_at Q e o p j n)
    (qi : am_mul Q e o q i l) (qj : am_mul Q e o q j u)
    (pk : rpow_at Q e o p k m) (lk : Smaller Q e o l k)
    (ku : Within Q e o k u) : BUlRoot Q e o q n m := by
  have hn := bmo_count w hp.1 pj
  have nn := bmo_live w hp.2.1 pj
  obtain ⟨v,nv,_⟩ := bmo_pow w hn hq
  have mult := bul_tally w ((multiplicity_power w hp pj p).1 am_refl) nv qj
  refine ⟨hn,nn,bmo_count w hp.1 pk,bmo_live w hp.2.1 pk,
    ⟨v,nv,(multiplicity_power_test w hp mult pk).mpr ku⟩,?_⟩
  intro x y hx nx xy my
  obtain ⟨t,tx⟩ := tally_exists w (hit_weight w p) hx nx
  have ht := tally_output w (hit_weight w p) tx
  obtain ⟨a,_,qt⟩ := cd_mul w hq ht
  have ka := (multiplicity_power_test w hp (bul_tally w tx xy qt) pk).mp my
  refine (multiplicity_power_test w hp tx pj).mpr ?_
  refine (bds_bound w (.inl (rpow_count pj)) ht).resolve_left ?_
  rintro ⟨d,hd,nd,td⟩
  obtain ⟨b,hb,bd⟩ := (rc_cases hd).resolve_left nd
  obtain ⟨c,tc⟩ := (an_group w).reversible.toProbeSum.total t b
  have ci := rc_injective w ((rc_add_step w bd tc).mp td) ij am_refl
  exact read_no_back w lk (within_trans w ka (be_mono w hq
    ⟨b,hb,(ag_rows w am_refl am_refl ci).mp tc⟩ qt qi))

#print axioms bul_digit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

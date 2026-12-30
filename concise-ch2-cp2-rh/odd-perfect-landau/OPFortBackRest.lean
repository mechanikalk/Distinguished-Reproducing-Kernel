import OPFortBackBlock

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Odd returns for all prime divisors give an odd return for
    their product, including all repeated copies. -/
theorem op_fort_back_rest (w : rw_marked Q e o f M D P)
    (pd : CountPrime Q e o d) (hp : CountPrime Q e o p)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (all : ∀ q, CountPrime Q e o q → CountDvd Q e o q r → OPFreePeriod Q e o d p q) :
    OPFreePeriod Q e o d p r := by
  refine row_count_descent w (fun x => CountDvd Q e o x r → OPFreePeriod Q e o d p x)
    ?_ hr (cd_self w hr)
  intro x hx ih xr
  rcases hs_row_cases w x e with xe|ne
  · have de : ¬ CountDvd Q e o d e := by
      rintro ⟨u,hu,du⟩
      exact pd.2.2.1 (factor_one w pd.1 hu du).1
    exact ⟨e,x,de,rpow_one w (cd_axis w hx),residue_of_row w hp.1 hp.2.1 hx xe⟩
  have nx : ¬ SameRow Q x o := by
    obtain ⟨u,_,xu⟩ := xr
    exact fun xo => nr ((am_zero w xu).mpr (.inl xo))
  obtain ⟨q,hq,m,hm,qm⟩ := count_prime_factor w hx nx ne
  have qr := cd_trans w (show CountDvd Q e o q x from ⟨m,hm,qm⟩) xr
  have mq := aq_comm w qm (cd_axis w hm)
  exact op_period_pair w pd hp.1 hp.2.1 qm (all q hq qr)
    (ih m hm (cd_drop w hm hq.1 nx mq hq.2.2.1) (cd_trans w ⟨q,hq.1,mq⟩ xr))

/-- The exceptional prime has unit residue at four, while seven
    has the residue of three. -/
theorem op_fort_back_class {S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (seven : IntrinsicSum Q t l S)
    (hs : CountPrime Q e o s) (sl : CongruentCount Q e o l s e) : ¬ SameRow Q s S := by
  intro eq
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have nl := roc_live w ht four
  have ts := residue_add_multiple w ht hl nl one (am_one_right w (cd_axis w hl)) seven
  have es := residue_trans w hl (residue_symm sl) (residue_of_row w hl nl hs.1 eq)
  have et := residue_trans w hl es (residue_symm ts)
  exact fixed_small_nonmultiple w hl nl hd nd ⟨d,hd,nd,az_rotate w three two four⟩
    (residue_gap_dvd w hl hd (an_swap w three) et)

#print axioms op_fort_back_rest
#print axioms op_fort_back_class
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

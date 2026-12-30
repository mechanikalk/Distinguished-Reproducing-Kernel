import BYwStep
import BYwLoss1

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- A positive amount a left after the entire divisor scan gives a
    contribution at every scale. Divisibility by a square would
    already expend the whole clearing, so the induction always
    removes a prime whose cofactor is free of that prime. -/
theorem byw_blocks (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hq : rc_count Q e o q)
    (ii : am_mul Q e o i i α) (ai : IntrinsicSum Q α i β) (be : IntrinsicSum Q β e k)
    (hJ : rc_count Q e o J) (hk : rc_count Q e o k) (hE : rc_count Q e o E)
    (hu : rc_count Q e o u) (hl : rc_count Q e o l) (lE : am_mul Q e o l E g)
    (base : ∀ n, rc_count Q e o n → ¬ SameRow Q n o → BYqMass Q e o G q l e n)
    (clear : ∀ p j, CountPrime Q e o p → Within Q e o p u →
      ¬ CountDvd Q e o p s → BWnRoot Q e o p j →
      ¬ CountDvd Q e o p h ∧ ¬ CountDvd Q e o p q ∧ Smaller Q e o J j ∧ CountDvd Q e o j E)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (mu : Within Q e o m u)
    (safe : BSpAvoid Q e o s m) (debt : BYwDebt Q e o J k E u m z)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (az : IntrinsicSum Q a z y)
    (ye : Within Q e o y E) : BYwScale Q e o G q g m a := by
  have hg := count_mul w hl hE lE
  have plus := (an_group w).reversible.toProbeSum.total
  refine count_prime_induction w hm nm (fun M => Within Q e o M u → BSpAvoid Q e o s M →
    ∀ z a y, BYwDebt Q e o J k E u M z → rc_count Q e o a → ¬ SameRow Q a o →
      IntrinsicSum Q a z y → Within Q e o y E → BYwScale Q e o G q g M a)
      ?_ ?_ mu safe z a y debt ha na az ye
  · intro M me _ _ z a y cost ha _ az ye
    have hz := byw_debt_count w hJ hk hE (count_move w (count_one w) (am_rev me)) cost
    exact byw_start w hl hE lE base me ha (within_trans w ⟨z,hz,az⟩ ye)
  intro p b M hp hb nb prev pb Mu ok z a y cost ha na az ye
  have hM := count_mul w hp.1 hb pb
  have nM := aq_live w pb hp.2.1 nb
  have pM : CountDvd Q e o p M := ⟨b,hb,pb⟩
  have bM : CountDvd Q e o b M := ⟨p,hp.1,aq_comm w pb (cd_axis w hb)⟩
  have pu := within_trans w (divisor_within w hp.1 nM pM) Mu
  obtain ⟨r,root⟩ := bwn_root w hp.1
  obtain ⟨keep,pq,gt,rl⟩ := clear p r hp pu (ok p hp pM) root
  have miss : ¬ CountDvd Q e o p b := by
    rintro ⟨d,hd,pd⟩
    obtain ⟨v,_,pp⟩ := cd_mul w hp.1 hp.1
    have ez := byw_debt_square w hJ hk hE hM hp pu root gt rl pp
      ⟨d,hd,am_compose w pp pd pb⟩ cost
    exact read_no_back w ⟨a,ha,na,an_swap w az⟩ (within_trans w ye ez)
  obtain ⟨t,_,ke⟩ := cd_mul w hk hE
  obtain ⟨c,hc,rc⟩ := cd_trans w rl ⟨k,hk,aq_comm w ke (cd_axis w hE)⟩
  obtain ⟨x,old⟩ := bo_exists w (byw_fee_data w hJ hk hE hb) (rc_null am_refl) hu
  have hx := byw_debt_count w hJ hk hE hb old
  obtain ⟨v,xc⟩ := plus x c
  have vz := byw_debt_step w hJ hk hE hb hp pu root gt rl pb miss ke rc old cost xc
  obtain ⟨f₁,ac⟩ := plus a c
  obtain ⟨f₂,av⟩ := plus a v
  have fE := within_trans w (bds_harmonic_add w (bo_inside w) vz av az) ye
  have fx := defect_assoc w ac (an_swap w xc) av
  have nf : ¬ SameRow Q f₁ o := fun fo => read_no_back w
    (show Smaller Q e o o a from ⟨a,ha,na,((an_group w).reversible.toProbeSum.zero (ra_origin w) a).1⟩)
    ⟨c,hc,(ag_rows w am_refl am_refl fo).mp ac⟩
  have small := prev (within_trans w (divisor_within w hb nM bM) Mu)
    (fun _ prime div => ok _ prime (cd_trans w div bM)) x f₁ f₂ old (count_add w ha hc ac) nf fx fE
  exact byw_step w hA hB mask path hq hg hb hp keep pq miss pb root ii ai be hk hc ha ke rc ac
    (within_trans w ⟨x,hx,fx⟩ fE) small

#print axioms byw_blocks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

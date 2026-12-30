import AbcLiftStop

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

variable {L F W : X}

/-- A restriction on the pair alone. Inspect each simultaneous odd
    power representation at or above L. The excess is measured against
    the radical of the base sum. No support parameter or label occurs. -/
def AbcLiftObstruction (Q : X → X → Prop) (e o L N x y : X) : Prop :=
  ∀ a b c n r i t d z m s q R u g A B v V, AbcPoint Q e o a b c n r →
    rc_count Q e o i → IntrinsicSum Q i i t → IntrinsicSum Q t e d →
    Within Q e o L d → AbcRaisedData Q e o a b c r t d x y z m s q R u g A B v V →
      ∃ W Z T E p I J K M', am_mul Q e o r d W ∧ am_mul Q e o N W Z ∧ Smaller Q e o Z g ∧
        am_mul Q e o N r T ∧ AbcLiftExcess Q e o g d E ∧ Smaller Q e o T E ∧
        CountPrime Q e o p ∧ CountDvd Q e o p E ∧ CountDvd Q e o p u ∧
        (¬ CountDvd Q e o p c) ∧ CountMultiplicity Q e o p E I ∧
        CountMultiplicity Q e o p d J ∧ CountMultiplicity Q e o p q K ∧
        IntrinsicSum Q J e M' ∧ IntrinsicSum Q M' I K

/-- An actual prime witness is obtained by factoring the measured
    excess. No choice of a prime common to different pairs is made. -/
theorem abc_lift_obstruction (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e h) {N : X} (hN : rc_count Q e o N) (nN : ¬ SameRow Q N o)
    (bound : AbcLiftBound Q e o k L N W)
    (miss : ∀ z m s, AbcPoint Q e o x y z m s → ¬ AbcEstimate Q e o z s k W) :
    AbcLiftObstruction Q e o L N x y := by
  intro a b c n r i t d z m s q R u g A B v V point hi ii td Ld data
  have keep := data
  obtain ⟨ad,_,out,_,nq,_,_,_,_,hg,ug,_⟩ := keep
  obtain ⟨_,_,_,_,hr,nr,_⟩ := abc_positive w point
  obtain ⟨U,hU,rd⟩ := cd_mul w hr (rpow_count ad)
  obtain ⟨Z,hZ,NU⟩ := cd_mul w hN hU
  obtain ⟨T,hT,Nr⟩ := cd_mul w hN hr
  have Zg := (abc_order w hg hZ).resolve_left fun gZ =>
    miss z m s out (bound a b c n r t d x y z m s q R u g A B v V U Z point data Ld rd NU gZ)
  obtain ⟨E,ex,nE,_⟩ := abc_lift_excess w hg (fun go => nq ((am_zero w ug).mpr (.inr go))) (rpow_count ad)
  have TE := (abc_order w ex.1 hT).resolve_left fun ET =>
    miss z m s out (abc_lift_allow w hN bound point (count_add w hi hi ii) td data Ld ex Nr ET)
  have ne : ¬ SameRow Q E e := by
    intro Ee
    obtain ⟨l,hl,lr⟩ := (rc_cases hT).resolve_left (aq_live w Nr nN nr)
    exact read_no_back w TE ⟨l,hl,(ag_rows w (am_rev Ee) am_refl am_refl).mp (an_swap w lr)⟩
  obtain ⟨p,hp,pE⟩ := count_prime_factor w ex.1 nE ne
  obtain ⟨I,J,K,N,EI,dJ,qK,JN,_,choice⟩ := abc_lift_tally w point two hi ii td data ex hp
  obtain ⟨_,pc,pu,NI⟩ := choice.resolve_left fun b => (multiplicity_support w hp EI).mp pE b.1
  exact ⟨U,Z,T,E,p,I,J,K,N,rd,NU,Zg,Nr,ex,TE,hp,pE,pu,pc,EI,dJ,qK,JN,NI⟩

/-- For each fixed positive N and index k, sufficiently late front
    labels force E > Nr and g > Nrd at every odd degree d ≥ k+2. -/
theorem abc_lift_front (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e h) (four : am_mul Q e o h h u)
    (hF : rc_count Q e o F) (nF : ¬ SameRow Q F o)
    {N : X} (hk : rc_count Q e o k) (hN : rc_count Q e o N) (nN : ¬ SameRow Q N o) :
    ∃ l L T, IntrinsicSum Q k e l ∧ IntrinsicSum Q l e L ∧ rc_count Q e o T ∧
      (¬ SameRow Q T o) ∧ ∀ Y x y, rc_count Q e o Y → Smaller Q e o T Y →
        AbcParcelFront Q e o F Y x y k → AbcLiftObstruction Q e o L N x y := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,kl⟩ := plus k e
  obtain ⟨K,lK⟩ := plus l e
  obtain ⟨_,_,_,H,_,_,_,_,hH,nH,bound⟩ :=
    abc_lift_uniform w two four (rc_succ hk kl) lK hN nN
  obtain ⟨T,hT,nT,fail⟩ := abc_lift_index w hF nF hk kl hH nH
  exact ⟨l,K,T,kl,lK,hT,nT,fun Y x y hY TY hit =>
    abc_lift_obstruction w two hN nN bound (fun z m s => fail Y x y z m s hY TY hit)⟩

#print axioms AbcLiftObstruction
#print axioms abc_lift_obstruction
#print axioms abc_lift_front
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

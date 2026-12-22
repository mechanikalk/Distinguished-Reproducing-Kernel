import AbcDirectOrder
import AbcDirectSquare
import AbcDirectHigh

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

variable {H N U V W A B I : X}

/-- All size and residue conditions are on the same sum. -/
def AbcDirectCase (Q : X → X → Prop) (e o d H N a b c n r i q U V B W : X) : Prop :=
  AbcPoint Q e o a b c n r ∧
    (¬ CountDvd Q e o d b) ∧ IntrinsicSum Q a c q ∧ (SameRow Q i a ∨ SameRow Q i c) ∧
    AbcFoldPair Q e o H d i q ∧ AbcDirectProbe Q e o a b c n d U ∧
    am_mul Q e o U U W ∧ CountDvd Q e o q W ∧
    (∀ p, CountPrime Q e o p → Within Q e o p H → ¬ CountDvd Q e o p U) ∧
    Smaller Q e o N U ∧ am_mul Q e o c U V ∧ am_mul Q e o N r B ∧
    Smaller Q e o B V

def AbcDirectRareAt (Q : X → X → Prop) (e o d H k N : X) : Prop :=
  ∀ a b c n r i q U V B W l, AbcDirectCase Q e o d H N a b c n r i q U V B W →
    IntrinsicSum Q k e l → AbcDirectCheck Q e o c r l U

/-- The question at degree two, restricted to square quotients whose
    repeated part avoids every prime through H and contains a square
    root of the quotient as a divisor. Both large tests are required. -/
def AbcDirectRare (Q : X → X → Prop) (e o d H : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ N, rc_count Q e o N ∧ (¬ SameRow Q N o) ∧
      AbcDirectRareAt Q e o d H k N

theorem abc_direct_restrict (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (all : AbcUniform Q e o) :
    AbcDirectRare Q e o d H := by
  intro k hk nk
  obtain ⟨N,hN,nN,test⟩ := abc_direct_forward w (abc_leg_two_prime w two).1 all k hk nk
  refine ⟨N,hN,nN,?_⟩
  rintro a b c n r i q U V B W l ⟨base,_,_,_,_,probe,_,_,_,_,cU,Nr,big⟩ kl
  exact test a b c n r U V B l base probe cU Nr big kl

/-- All conditions on the square quotient are supplied together
    when the initial sum has q > Ns. -/
theorem abc_direct_case (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (dH : Within Q e o d H)
    (point : AbcPoint Q e o i j q m s) (pair : AbcFoldPair Q e o H d i q)
    (hN : rc_count Q e o N) (Ns : am_mul Q e o N s A)
    (high : Smaller Q e o A q) :
    ∃ a b c n r U V B W, AbcDirectCase Q e o d H N a b c n r i q U V B W ∧
      ∀ k l, IntrinsicSum Q k e l → rc_count Q e o l → AbcDirectCheck Q e o c r l U →
        AbcEstimate Q e o q s k e := by
  have hd := abc_leg_two_prime w two
  have jq := (abc_support_coprime w point.1 point.2.1 point.2.2.2.2.2.1 point.2.2.2.2.1).2
  have miss (p : X) (hp : CountPrime Q e o p) (pH : Within Q e o p H) : ¬ CountDvd Q e o p q :=
    fun pq => hp.2.2.1 (jq p hp.1 (abc_fold_small w point pair hp.1 hp.2.1 pH) pq)
  obtain ⟨a,c,other,ac,same⟩ := abc_direct_sort w point two (miss d hd dH)
  obtain ⟨b,n,r,x,y,z,M',S,U,base,odd,data⟩ := abc_direct_order w other ac two (miss d hd dH)
  have probe := abc_direct_square w base two odd data
  obtain ⟨hc,_,_,_,hr,_⟩ := abc_positive w base
  obtain ⟨V,_,cU⟩ := cd_mul w hc probe.1
  obtain ⟨B,_,Nr⟩ := cd_mul w hN hr
  obtain ⟨W,_,UU⟩ := cd_mul w probe.1 probe.1
  obtain ⟨NU,BV⟩ := abc_direct_high w base other two odd data hN Ns high cU Nr
  have Uq := abc_direct_dvd w base hd.2.1 data
  have qW : CountDvd Q e o q W := by
    obtain ⟨_,v,_,hv,_,vq,_⟩ := pair
    have vv := (rpow_step w (rpow_one w (cd_axis w hv)) two).mp vq
    exact abc_direct_dense w base two odd data hv vv UU
  exact ⟨a,b,c,n,r,U,V,B,W,⟨base,odd,other.2.2.2.2.2.1,same,pair,probe,UU,qW,
    fun p hp pH pU => miss p hp pH (cd_trans w pU Uq),NU,cU,Nr,BV⟩,
    fun _ _ => abc_direct_convert w base other two odd data⟩

theorem abc_direct_trial_high (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (dH : Within Q e o d H)
    (point : AbcPoint Q e o i j q m s) (pair : AbcFoldPair Q e o H d i q)
    (hl : rc_count Q e o l) (hN : rc_count Q e o N) (Ns : am_mul Q e o N s A)
    (high : Smaller Q e o A q) (kl : IntrinsicSum Q k e l)
    (test : AbcDirectRareAt Q e o d H k N) :
    AbcEstimate Q e o q s k e := by
  obtain ⟨a,b,c,n,r,U,V,B,W,entry,back⟩ := abc_direct_case w two dH point pair hN Ns high
  exact back k l kl hl (test a b c n r i q U V B W l entry kl)

#print axioms AbcDirectCase
#print axioms AbcDirectRareAt
#print axioms AbcDirectRare
#print axioms abc_direct_restrict
#print axioms abc_direct_case
#print axioms abc_direct_trial_high
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

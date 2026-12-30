import BYoBound
import BYoResponse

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

/-- The cutoff may depend on the prime. There is no choice of scale
    once its two observed losses have been fixed. -/
theorem byo_cap (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hi : rc_count Q e o i) (hp : CountPrime Q e o p)
    (scan : BYoScan Q e o A B p F x y t d) (test : BYoTest Q e o A B p i F G x y t d)
    (two : IntrinsicSum Q e e a) (four : IntrinsicSum Q a a c) (eight : IntrinsicSum Q c c k) :
    BEAfter Q e o G p k := by
  obtain ⟨b,hb,late⟩ := test
  refine ⟨b,hb,?_⟩
  intro n u hn nn bn orig
  obtain ⟨q,pc⟩ := (an_group w).reversible.toProbeSum.total p p
  obtain ⟨l,_,qb⟩ := cd_mul w (count_add w hp.1 hp.1 pc) hn
  obtain ⟨N,δ,hN,nN,low,high,_,_,pu,all⟩ :=
    byo_response (A := A) (B := B) w data hi hp hn nn pc qb orig
  obtain ⟨v,z,left,right,diff⟩ := all F x y t d scan
  obtain ⟨first,last⟩ := late N v z δ hN nN (within_trans w bn low) left right diff
  obtain ⟨_,_,_,_,_,_,_,_,pp,mz,_,_,_,_,_,_,_,_,td,ht,_,_,hd,_⟩ := scan
  exact byo_bound w hp.1 hn (bo_signed w (bo_sum_data w data) orig) ht hd pp mz td
    two four eight pc qb hN high pu first last

/-- It suffices to keep the same prefix and insertion on an unbounded
    set of primes. Each prime supplies only its two position weights. -/
theorem byo_reverse (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hi : rc_count Q e o i)
    (often : ∀ r, rc_count Q e o r → ∃ p, CountPrime Q e o p ∧ Within Q e o r p ∧
      ∃ t d, BYoScan Q e o A B p F x y t d ∧ BYoTest Q e o A B p i F G x y t d) :
    BOThin Q e o G := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,two⟩ := plus e e
  obtain ⟨c,four⟩ := plus a a
  obtain ⟨k,eight⟩ := plus c c
  have ha := rc_succ (count_one w) two
  have hc := count_add w ha ha four
  have hk := count_add w hc hc eight
  have nk : ¬ SameRow Q k o := fun ko => ri_two_live w two
    (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w ha)
      ((ag_rows w am_refl am_refl (ro_proper w (roc_nonnegative w hc)
        (roc_nonnegative w hc) ((ag_rows w am_refl am_refl ko).mp eight)).1).mp four)).1
  apply (be_after w).mpr
  intro j hj _
  obtain ⟨r,hr,kj⟩ := cd_mul w hk hj
  obtain ⟨p,hp,rp,t,d,scan,test⟩ := often r hr
  obtain ⟨b,hb,late⟩ := byo_cap w data hi hp scan test two four eight
  refine ⟨b,hb,?_⟩
  intro n u hn nn bn orig
  have hu := bo_signed w (bo_sum_data w data) orig
  exact be_reduce w hk nk hj (count_one w) hn hu kj (am_one_right w (cd_axis w hk))
    (byo_less w hr hp.1 hp.2.1 hk hn hu rp (late n u hn nn bn orig))

#print axioms byo_cap
#print axioms byo_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

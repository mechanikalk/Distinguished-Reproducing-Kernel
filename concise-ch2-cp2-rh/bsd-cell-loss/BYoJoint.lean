import BYoRun
import BYoFailure
import BYoDirect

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

/-- At every layer, each single successful prime gives a cap and
    hence regularity across all layers. For any proposed cutoff there is
    one later n failing simultaneously for every actual cell at all
    sufficiently large primes. The last clause keeps a prescribed pick
    and a fixed insertion throughout the successor comparison. -/
def BYoJoint (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    (∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      (∀ p F x y t d, CountPrime Q e o p → BYoScan Q e o A B p F x y t d →
        BYoTest Q e o A B p i F G x y t d →
        ∀ j H, BORepeat Q e o (BUCoeff Q e o A B h) j H →
          BWnSlope Q e o H ∧ BWnFlat Q e o H) ∧
      ∀ b, rc_count Q e o b →
        ∃ n u, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧
          BOTotal Q e o G n u ∧ ¬ Box Q e o u e ∧ BVOutside Q e o (BYoFailure Q e o A B i G n u)) ∧
    ∀ i C F, BVPick Q e o A B i C F →
      ∃ G, BORepeat Q e o (BUCoeff Q e o A B h) i G ∧
        ∀ j x y, IntrinsicSum Q i e j → BUPoint Q e o A B x y → BVFresh Q F x →
          (BOFades Q e o (BUCoeff Q e o A B h) j ↔
            BVOutside Q e o (fun p => BYoRun Q e o A B h i j C F G x y p ∧
              ∀ t d, BYoScan Q e o A B p F x y t d →
                BYoTest Q e o A B p j F (BODiv Q e o G) x y t d)) ∧
          ∀ b, rc_count Q e o b →
            ∃ n u, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧
              BOTotal Q e o (BODiv Q e o G) n u ∧ ¬ Box Q e o u e ∧
              BVOutside Q e o (fun p => BYoRun Q e o A B h i j C F G x y p ∧
                BYoFailure Q e o A B j (BODiv Q e o G) n u p)

theorem byo_joint (w : rw_marked Q e o f M D P) (core : BYoCore Q e o) : BYoJoint Q e o := by
  intro A B h hA hB mask nh
  have src := (bu_reading w hA hB mask).1
  constructor
  · intro i G path
    obtain ⟨hi,data⟩ := bo_layer w src path
    constructor
    · intro p F x y t d hp scan test
      have plus := (an_group w).reversible.toProbeSum.total
      obtain ⟨a,two⟩ := plus e e
      obtain ⟨c,four⟩ := plus a a
      obtain ⟨k,eight⟩ := plus c c
      have ha := rc_succ (count_one w) two
      have hc := count_add w ha ha four
      have hk := count_add w hc hc eight
      obtain ⟨b,hb,late⟩ := byo_cap w data hi hp scan test two four eight
      refine core A B h hA hB mask nh i G k path hk ⟨b,hb,?_⟩
      intro n u hn nn bn orig
      exact byo_less w (count_one w) hp.1 hp.2.1 hk hn (bo_signed w (bo_sum_data w data) orig)
        (be_pos w hp.1 hp.2.1) (late n u hn nn bn orig)
    intro b hb
    obtain ⟨n,u,hn,nn,bn,orig,big⟩ := byo_peak w hA hB mask nh path hb
    exact ⟨n,u,hn,nn,bn,orig,big,byo_failure w data hi hn nn orig big⟩
  intro i C F pick
  obtain ⟨G,path,steps⟩ := bpy_steps w hA hB mask nh pick
  refine ⟨G,path,?_⟩
  intro j x y ij pt fresh
  have runs := byo_run w hA hB mask nh pick path steps ij pt fresh
  refine ⟨byo_fixed w src path ij runs,?_⟩
  intro b hb
  have next := bo_more path ij
  obtain ⟨hj,data⟩ := bo_layer w src next
  obtain ⟨n,u,hn,nn,bn,orig,big⟩ := byo_peak w hA hB mask nh next hb
  exact ⟨n,u,hn,nn,bn,orig,big,bv_join w runs (byo_failure w data hj hn nn orig big)⟩

#print axioms BYoJoint
#print axioms byo_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

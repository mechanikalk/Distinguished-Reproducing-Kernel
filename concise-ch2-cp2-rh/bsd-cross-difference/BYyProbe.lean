import BYyCopies
import BYySame
import BYyHit
import BYyAt
import BYyGrowth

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

theorem byy_empty (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) k G)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (ph : am_mul Q e o p h g) (right : BORepeat Q e o (BUCoeff Q e o A B g) k H) :
    BYyCopies Q e o A B p k (fun _ _ => False) G H k := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have hk := (bo_layer w (bu_reading w hA hB mask).1 path).1
  obtain ⟨_,grid,_⟩ := bu_count w hA hB hp
  obtain ⟨m,a,b,pp,scan,_⟩ := bv_first grid
  have base : BARead Q e o A B p (fun _ _ => False) a b := ⟨m,pp,scan⟩
  exact byy_copies w hA hB mask hp keep path ph right hk
    (fun _ => byy_actual w hA hB mask hp keep base base (zero a).2 (zero k).1 path ph right)

/-- Only the unmarked and marked outputs of G at p occur in the
    test. All later conclusions use that very prime and path. -/
theorem byy_probe (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) k G)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (ph : am_mul Q e o p h g) (right : BORepeat Q e o (BUCoeff Q e o A B g) k H)
    (hq : rc_count Q e o q) (copies : BYyCopies Q e o A B p k F G H q) :
    (BYyHit Q e o A B p k F G ↔ SameRow Q q o) ∧
    (BYyHit Q e o A B p k F G ↔ BYyBounded Q e o (BYyChange Q e o A B p k F G H)) ∧
    (BYySmall Q e o (BYyChange Q e o A B p k F G H) ↔
      BYyHit Q e o A B p k F G ∨ BOFades Q e o (BUCoeff Q e o A B h) k) ∧
    (BYyHit Q e o A B p k F G →
      (∀ n u v, rc_count Q e o n → ¬ SameRow Q n o →
        BMvRead Q e o A B p k F G n u → BOTotal Q e o H n v → SameRow Q u v) ∧
      (BYySmall Q e o (BMvRead Q e o A B p k F G) ↔ BOFades Q e o (BUCoeff Q e o A B h) k)) := by
  have hk := (bo_layer w (bu_reading w hA hB mask).1 path).1
  obtain ⟨_,_,_,_,out,_⟩ := bmv_filter w hA hB mask path hp keep ph right
  have empty := byy_empty w hA hB mask path hp keep ph right
  have hit := byy_hit w hp out (byy_at w hA hB mask path hp hk empty)
    (byy_at w hA hB mask path hp hq copies)
  obtain ⟨bound,small⟩ := byy_growth w hA hB mask nh path hp hq copies
  refine ⟨hit,hit.trans bound.symm,small.trans ?_,fun pass =>
    byy_same w hA hB mask hp keep path ph right copies (hit.mp pass)⟩
  constructor
  · rintro (zero|fade)
    · exact .inl (hit.mpr zero)
    exact .inr fade
  rintro (test|fade)
  · exact .inl (hit.mp test)
  exact .inr fade

#print axioms byy_empty
#print axioms byy_probe
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

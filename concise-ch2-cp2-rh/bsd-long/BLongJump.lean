import BLongDelta
import BLongCover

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

/-- With precisely one copy of p in the clearing, a single pass
    changes the discrepancy at every prime, including a masked one. -/
theorem blong_jump (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (unit : F e e) (path : BORepeat Q e o F i G)
    (hp : CountPrime Q e o p) (pr : IntrinsicSum Q p e r)
    (rr : am_mul Q e o r r n) (nt : am_mul Q e o n r t)
    (hm : rc_count Q e o m) (miss : ¬ CountDvd Q e o p m) (pm : am_mul Q e o p m l)
    (first : BLongError Q e o G p r n l t E)
    (second : BLongError Q e o (BODiv Q e o G) p r n l t J)
    (ex : IntrinsicSum Q E x J) : ¬ BPEven Q e o p x := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hr := rc_succ hp.1 pr
  have ht := count_mul w (count_mul w hr hr rr) hr nt
  obtain ⟨u,_,tm⟩ := cd_mul w ht hm
  obtain ⟨s,ju⟩ := plus J u
  obtain ⟨δ,xu⟩ := plus x u
  obtain ⟨j,ij⟩ := plus i e
  have hit := blong_delta w data unit path (bo_more path ij) ij hp pr rr nt hm pm
    first second (am_one_right w (cd_axis w hm)) tm ju (az_rotate w ex xu ju)
  intro even
  exact bp_odd_product w hp (.inl ht) (.inl hm) (blong_coprime w hp pr rr nt)
    (fun ev => miss (bp_even_count w hp hm ev)) tm (bp_even_diff w hit even (an_swap w xu))

#print axioms blong_jump
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

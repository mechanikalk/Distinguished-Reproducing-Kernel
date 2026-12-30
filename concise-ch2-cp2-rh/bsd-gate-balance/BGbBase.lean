import BGeReturn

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

/-- The fixed precision used for an integer comparison. -/
def BGbEight (Q : X → X → Prop) (e m : X) : Prop :=
  ∃ a b, IntrinsicSum Q e e a ∧ IntrinsicSum Q a a b ∧ IntrinsicSum Q b b m

/-- Compare u times the complementary total plus v times the unit
    triangle with one fixed fraction of that same triangle. -/
def BGbCheck (Q : X → X → Prop) (e o m v u : X) (F : X → X → Prop) : Prop :=
  ∃ b, rc_count Q e o b ∧
    ∀ n x t a z r s, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      BOTotal Q e o F n x → BOTotal Q e o (BAOnes Q e) n t →
      am_mul Q e o u x a → am_mul Q e o v t z →
      IntrinsicSum Q a z r → am_mul Q e o m r s → Box Q e o s t

/-- Read the complement of F at p and add k for the marked hits. -/
def BGbAt (Q : X → X → Prop) (e o A B i j m k p : X) (F G : X → X → Prop) : Prop :=
  ∃ a s d b l y v u,
    BARead Q e o A B p F a s ∧ IntrinsicSum Q a e d ∧
    IntrinsicSum Q d k b ∧ rc_count Q e o l ∧ IntrinsicSum Q l e p ∧
    rpow_at Q e o l i y ∧ rpow_at Q e o p j v ∧ am_mul Q e o b y u ∧
    BGbCheck Q e o m v u
      (BODiv Q e o (BFsKeep Q o (fun x => ¬ BFsInside Q e o p x) G))

/-- The prime can depend on the requested lower bound. The count
    and the precision are fixed before any prime or endpoint. -/
def BGbTail (Q : X → X → Prop) (e o A B h n r i j m k : X) (G : X → X → Prop) : Prop :=
  ∀ t, rc_count Q e o t → ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧
    BCeWide Q e o r p ∧ Smaller Q e o t p ∧ BGbAt Q e o A B i j m k p (BCeGate Q e o n r) G

theorem bgb_eight (w : rw_marked Q e o f M D P) :
    ∃ m, BGbEight Q e m := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,two⟩ := add e e
  obtain ⟨b,four⟩ := add a a
  obtain ⟨m,eight⟩ := add b b
  exact ⟨m,a,b,two,four,eight⟩

theorem bgb_size (w : rw_marked Q e o f M D P) (eight : BGbEight Q e m) :
    rc_count Q e o m ∧ ¬ SameRow Q m o := by
  obtain ⟨a,b,two,four,more⟩ := eight
  have ha := rc_succ (count_one w) two
  have hb := count_add w ha ha four
  have live := fun {x y : X} (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
      (xx : IntrinsicSum Q x x y) (yo : SameRow Q y o) =>
    nx (count_bound_antisymm w
      ⟨x,hx,(ag_rows w am_refl am_refl yo).mp xx⟩ ⟨x,hx,((an_group w).reversible.toProbeSum.zero (ra_origin w) x).1⟩)
  exact ⟨count_add w hb hb more,live hb (live ha (ri_two_live w two) four) more⟩

#print axioms BGbEight
#print axioms BGbCheck
#print axioms BGbAt
#print axioms BGbTail
#print axioms bgb_eight
#print axioms bgb_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import BYeRise
import BZkRead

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

/-- The count at a prefix and its predecessor. No cell is deleted. -/
def BYePoint (Q : X → X → Prop) (e o p m : X) (H : X → Prop) (x y : X) : Prop :=
  ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ Within Q e o t m ∧
    BVCell Q e o p x y t ∧ BYeRise Q e o H t

theorem bye_point (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (pp : am_mul Q e o p p m) (pair : BCeIn Q e o r x y) :
    BYePoint Q e o p m (BBHit Q e o f K L A B p) x y ↔ BUPoint Q e o A B x y := by
  have law := fun t (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
      (cell : BVCell Q e o p x y t) =>
    (bye_rise w kc lc (be_integer w ar) (be_integer w br) hp ht nt).trans
      ((bb_hit w kc lc).trans (bce_hit w hr ar br hp wide pair cell))
  constructor
  · rintro ⟨t,ht,nt,_,cell,rise⟩
    exact (law t ht nt cell).mp rise
  intro pt
  obtain ⟨t,ht,nt,tm,cell⟩ := bce_seen w hp wide pp pair
  exact ⟨t,ht,nt,tm,cell,(law t ht nt cell).mpr pt⟩

/-- The same scan works on all the finite line calculations at once. -/
theorem bye_window (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (pp : am_mul Q e o p p m) :
    ∀ C t, BZkRead Q e o r C (BYePoint Q e o p m (BBHit Q e o f K L A B p)) t ↔
      BZkRead Q e o r C (BUPoint Q e o A B) t := by
  have eq := fun x y (pair : BCeIn Q e o r x y) => bye_point w kc lc hr ar br hp wide pp pair
  exact fun _ _ => ⟨bzk_extend w (bo_inside w) (fun _ _ h => (eq _ _ h).mp),
    bzk_extend w (bo_inside w) (fun _ _ h => (eq _ _ h).mpr)⟩

#print axioms BYePoint
#print axioms bye_point
#print axioms bye_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

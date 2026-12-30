import BYyChange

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

/-- At the prime itself only the unit contributes to the stride.
    The signed change therefore reads the exact number of copies. -/
theorem byy_at (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) k G)
    (hp : CountPrime Q e o p) (hq : rc_count Q e o q)
    (copies : BYyCopies Q e o A B p k F G H q) :
    ∀ δ, BYyChange Q e o A B p k F G H p δ ↔ SameRow Q δ q := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have op : Smaller Q e o o p := ⟨p,hp.1,hp.2.1,(zero p).1⟩
  have unit : ∀ y, BKAt Q e o G p p y → SameRow Q y e :=
    fun _ atp => grp.single (bk_single w data one hp.1 hp.2.1
      (rc_null am_refl) op (zero p).2 atp) (zero e).1
  intro δ
  constructor
  · intro change
    obtain ⟨y,atp,qy⟩ := (copies p δ hp.1 hp.2.1).mp change
    exact am_congr w qy (am_one_right w (cd_axis w hq)) am_refl (unit y atp)
  intro eq
  obtain ⟨y,atp⟩ := (bk_at_data w data hp.1).1 p hp.1 hp.2.1
  exact (copies p δ hp.1 hp.2.1).mpr
    ⟨y,atp,am_move w (am_one_right w (cd_axis w hq)) am_refl (am_rev (unit y atp)) (am_rev eq)⟩

#print axioms byy_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

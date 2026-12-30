import BYdChange
import BYdHit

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

/-- At a wide prime a missed pair changes nothing. A genuine pair
    gives the complete fading question at this depth, regardless of
    the status of the pair under the independent extension rule. -/
theorem byd_test (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (hr : rc_count Q e o r)
    (ar : Box Q e o A r) (br : Box Q e o B r)
    (wide : BCeWide Q e o r p) (pair : BCeIn Q e o r x y) :
    BYdChange Q e o A B p i (fun _ _ => False) G x y ↔
      (BUPoint Q e o A B x y → BOFades Q e o (BUCoeff Q e o A B h) i) := by
  have src := (bu_reading w hA hB mask).1
  obtain ⟨hi,data⟩ := bo_layer w src path
  have fade := bo_replace w src src (fun a _ _ ha na => src.2.2 a a _ _ ha na am_refl) path am_refl
  obtain ⟨_,grid,_,_⟩ := bu_count w hA hB hp
  obtain ⟨m,c,s,pp,scan,_⟩ := bv_first grid
  have read : BARead Q e o A B p (fun _ _ => False) c s := ⟨m,pp,scan⟩
  obtain ⟨t,ht,nt,tm,cell⟩ := bce_seen w hp wide pp pair
  have eq := bce_hit w hr ar br hp wide pair cell
  rcases bu_decide w hA hB hp ht with yes|no
  · have seen : BQSeen Q e o (BVLeft Q e o A B p (fun _ _ => False)) m t :=
      ⟨ht,nt,tm,yes,fun h => by obtain ⟨_,_,bad,_⟩ := h; exact bad⟩
    have both := (byd_change w data hi hp pp scan cell seen).trans fade.symm
    exact ⟨fun s _ => both.mp s,fun r => both.mpr (r (eq.mp yes))⟩
  refine ⟨fun _ pt => (no (eq.mpr pt)).elim,?_⟩
  intro _ k hk _
  refine ⟨o,rc_null am_refl,?_⟩
  intro n u v z hn nn _ orig alt vz
  have also := (byd_skip w hp read cell (fun h => no h.1)).mpr alt
  have uv := (byd_supply w data hp hi read hn nn).2 _ _ orig also
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have zo := (an_group w).cancel vz (zero v).2 uv
  obtain ⟨d,hd,sq⟩ := cd_mul w hn hn
  exact ⟨o,d,d,am_move w (am_zero_right w (cd_axis w hk)) am_refl (am_rev zo) am_refl,
    sq,am_one_left,o,rc_null am_refl,⟨d,hd,(zero d).1⟩,.inl am_refl⟩

#print axioms byd_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

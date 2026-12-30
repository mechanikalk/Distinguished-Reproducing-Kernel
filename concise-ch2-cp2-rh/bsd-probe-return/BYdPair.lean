import BYdBase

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

/-- At least one entry exceeds k at every sufficiently large prime. -/
theorem byd_pair (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hk : rc_count Q e o k) :
    BVOutside Q e o (fun p => ∃ n x, rc_count Q e o n ∧ Within Q e o p n ∧
      (SameRow Q n p ∨ am_mul Q e o p p n) ∧ G n x ∧ ¬ Box Q e o x k) := by
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨J,hJ,ii⟩ := cd_mul w hi hi
  obtain ⟨a,ki⟩ := plus k i
  obtain ⟨b,hb,mul⟩ := cd_mul w (count_add w hk hi ki) hk
  obtain ⟨c,add⟩ := plus J b
  obtain ⟨d,last⟩ := plus c k
  have hd := count_add w (count_add w hJ hb add) hk last
  refine bv_map (bv_join w (bv_keep ((bu_mask w hA hB).2 h mask).1 nh) (bce_after w hd)) ?_
  rintro p hp ⟨keep,dp⟩
  obtain ⟨q,hq,pp⟩ := cd_mul w hp.1 hp.1
  have nq := aq_live w pp hp.2.1 hp.2.1
  obtain ⟨x,px⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨y,qy⟩ := data.1 q hq nq
  rcases bhw_box w (data.2.1 _ _ hp.1 hp.2.1 px) hk with bx|nx
  · rcases bhw_box w (data.2.1 _ _ hq nq qy) hk with by'|ny
    · exact (read_no_back w dp (byd_base w hA hB mask path hp keep pp ii ki mul add last px bx
        (fun _ read => bo_box w (data.2.2 q q _ _ hq nq am_refl qy read) by'))).elim
    exact ⟨q,y,hq,be_mono w hp.1 (be_pos w hp.1 hp.2.1)
      (am_one_right w (cd_axis w hp.1)) pp,.inr pp,qy,ny⟩
  exact ⟨p,x,hp.1,bo_inside w,.inl am_refl,px,nx⟩

#print axioms byd_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

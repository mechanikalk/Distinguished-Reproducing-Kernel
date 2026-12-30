import BZbOuter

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- In a successful prime comparison, the surviving grid and the
    actual signed entry at depth k add to p. No freely chosen weight. -/
theorem bzb_cells (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) k G)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h) :
    BYyHit Q e o A B p k F G ↔
    ∃ c d a, BARead Q e o A B p F c d ∧ G p a ∧ IntrinsicSum Q c a p := by
  have src := (bu_reading w hA hB mask).1
  obtain ⟨hk,data⟩ := bo_layer w src path
  obtain ⟨a,pa⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨N,grid,hN,_⟩ := bu_count w hA hB hp
  obtain ⟨m,b,y,pp,scan,be⟩ := bv_first grid
  have base : BARead Q e o A B p (fun _ _ => False) b y := ⟨m,pp,scan⟩
  have unit := bk_unit w (bu_start am_refl am_refl) path
  have grp := an_group w
  obtain ⟨R,ep⟩ := grp.reversible.toProbeSum.total e p
  obtain ⟨u,pu,Nu⟩ := bu_prime w hp hN grid keep ep
  obtain ⟨l,bu⟩ := grp.reversible.toProbeSum.total b u
  have lp := grp.cancel (az_rotate w (an_swap w be) bu Nu) ep am_refl
  have bp := (ag_rows w am_refl am_refl lp).mp bu
  constructor
  · intro hit
    have pass := hit
    obtain ⟨_,_,_,⟨c,d,_,_,_,_,_,obs,_⟩,_⟩ := hit
    have ck := (byy_local w data unit hp hk base obs).mp pass
    have uk := bo_prime w src (bu_start am_refl am_refl) path hp pu pa
    exact ⟨c,d,a,obs,pa,az_rotate w ck (an_swap w uk) bp⟩
  rintro ⟨c,d,x,obs,px,cx⟩
  have ux := bo_prime w src (bu_start am_refl am_refl) path hp pu px
  obtain ⟨v,ck⟩ := grp.reversible.toProbeSum.total c k
  have vu := defect_assoc w ck (an_swap w ux) cx
  have vb := grp.cancel (an_swap w vu) (an_swap w bp) am_refl
  exact (byy_local w data unit hp hk base obs).mpr ((ag_rows w am_refl am_refl vb).mp ck)

#print axioms bzb_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

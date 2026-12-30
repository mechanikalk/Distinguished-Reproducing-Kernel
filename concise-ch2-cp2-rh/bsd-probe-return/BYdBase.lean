import BYcReturn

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

/-- Simultaneous bounds by k at a prime and its square force
    p ≤ i² + (k+i)k + k. -/
theorem byd_base (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (pp : am_mul Q e o p p q) (ii : am_mul Q e o i i J)
    (ki : IntrinsicSum Q k i α) (mul : am_mul Q e o α k β)
    (add : IntrinsicSum Q J β γ) (last : IntrinsicSum Q γ k δ)
    (px : G p x) (bx : Box Q e o x k) (all : ∀ y, G q y → Box Q e o y k) :
    Within Q e o p δ := by
  have src := bu_reading w hA hB mask
  obtain ⟨hi,data⟩ := bo_layer w src.1 path
  have unit : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have one := bk_unit w unit path
  obtain ⟨_,⟨r,_,hr,cut⟩,_⟩ := (bu_mask w hA hB).2 h mask
  obtain ⟨l,hl,rr⟩ := cd_mul w hr.1 hr.1
  obtain ⟨g,pg⟩ := src.1.1 p hp.1 hp.2.1
  obtain ⟨a,ra⟩ := src.1.1 r hr.1 hr.2.1
  obtain ⟨u,ru⟩ := data.1 r hr.1 hr.2.1
  obtain ⟨z,lz⟩ := data.1 l hl (aq_live w rr hr.2.1 hr.2.1)
  obtain ⟨y,qy⟩ := data.1 q (count_mul w hp.1 hp.1 pp) (aq_live w pp hp.2.1 hp.2.1)
  have ao := (src.2.1 r hr).2 cut r a (cd_self w hr.1) ra
  have iu := (rc_add_zero w ao).mp (an_swap w (bo_prime w src.1 unit path hr ra ru))
  obtain ⟨_,hz,_,v,iv,s,hs,zs⟩ :=
    bpy_column w hA hB mask hr cut path (rpow_one w (cd_axis w hr.1)) rr ru lz
  have zj := (ag_rows w am_refl am_refl (am_congr w iv ii am_refl (am_rev iu))).mp zs
  obtain ⟨t,m,n,pe,go,yt,zn⟩ := bpy_full w hA hB mask hp keep pg hr cut pp rr path
    (rpow_zero (cd_axis w hp.1)) (rpow_zero (cd_axis w hr.1))
    (am_one_right w (cd_axis w (count_mul w hp.1 hp.1 pp)))
    (am_one_right w (cd_axis w hl)) (am_one_right w (cd_axis w hp.1)) one px qy lz
  have tp := am_congr w pe (am_one_right w (cd_axis w hp.1)) am_refl am_refl
  have bg := bq_box_diff w bx (be_self w hi) (bo_prime w src.1 unit path hp pg px) ki
  have bz : Box Q e o z J := ⟨z,hz,⟨s,hs,zj⟩,.inl am_refl⟩
  have bn := be_plus w bz (bq_box_mul w bg bx go mul) zn add
  exact bk_upper w (bo_box w tp (bq_box_diff w bn (all _ qy) (an_swap w yt) last))

#print axioms byd_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

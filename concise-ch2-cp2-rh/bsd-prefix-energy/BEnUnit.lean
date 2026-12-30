import BEnUniform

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
variable {E₀ : X → Prop}

/-- The first magnitude contributes the entire clearing multiplier.
    Every later prefix retains at least that contribution. -/
theorem ben_unit (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (unit : G e e) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (last : BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) l) o n v) :
    rc_count Q e o v ∧ ¬ SameRow Q v o := by
  have he := count_one w
  have part : ∀ j x, BSpSlice Q e o (BSmSize Q e o G) l j x →
      BNpPart Q e o (BSmSize Q e o G) l j x := by
    rintro j x ⟨q,y,hq,jq,entry,qy⟩
    exact .inr ⟨q,y,hq,jq,entry,.inl ⟨entry.1,qy⟩⟩
  have first : BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) l) o e l := by
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    exact bo_next (rc_null am_refl) (bo_start am_refl am_refl) (zero e).1
      (.inl ⟨cd_zero w he am_refl,l,
        ⟨l,e,hl,am_one_left,⟨he,e,unit,.inl am_refl⟩,am_one_right w (cd_axis w hl)⟩,
        (zero l).1⟩)
  have src := bnp_part w (bmag_size_data w data) hl
  obtain ⟨d,hd,ld⟩ := (bsz_flat_mono w src (fun _ _ _ _ => bnp_count w)
    he hn (be_pos w hn nn) (bsx_scan part first) (bsx_scan part last)).2
  exact ⟨count_add w hl hd ld,fun vo => nl (ro_proper w
    (roc_nonnegative w hl) (roc_nonnegative w hd) ((ag_rows w am_refl am_refl vo).mp ld)).1⟩

#print axioms ben_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

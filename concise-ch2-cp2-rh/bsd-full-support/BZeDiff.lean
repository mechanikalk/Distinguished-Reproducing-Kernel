import BZeDiffBase
import BZeForward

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


/-- Two applications of the same signed difference give F as
    G plus the p-spaced copy of G plus the p²-spaced copy of F.
    Only this last spacing must pay for the preceding estimate. -/
theorem bze_diff (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (hp : CountPrime Q e o p)
    (rel : BSpDiff Q e o p F G)
    (hs : rc_count Q e o s) (sj : IntrinsicSum Q s e j)
    (ee : IntrinsicSum Q e e v) (ve : IntrinsicSum Q v e u)
    (uq : IntrinsicSum Q u e q) (ul : am_mul Q e o u q l)
    (lj : Within Q e o l j) (uj : rpow_at Q e o u j r)
    (hc : rc_count Q e o c) (rc : am_mul Q e o r c d)
    (band : BZcBand Q e o j s c G) : BZcBand Q e o j s d F := by
  have hv := rc_succ (count_one w) ee
  have hu := rc_succ hv ve
  have hd := count_mul w (bmo_count w hu uj) hc rc
  have step := bk_stride w data hp.1 hp.2.1
  have twice := bk_stride w step hp.1 hp.2.1
  have right := bk_stride w out hp.1 hp.2.1
  obtain ⟨m,hm,pp⟩ := cd_mul w hp.1 hp.1
  have pm := be_mono w hp.1 (be_pos w hp.1 hp.2.1)
    (am_one_right w (cd_axis w hp.1)) pp
  obtain ⟨a,ha,na,ea⟩ := bzc_above w hp (bo_inside w)
  have vp := bds_harmonic_add w (bo_inside w) (be_pos w ha na) ee ea
  have qm := be_both w hv hp.1 vp ((ri_double w ee).mpr ((rc_add_step w ee ve).mpr uq)) pp
  have save := bze_safe w hs sj ee ve uq ul lj uj hm qm
  intro n x hn nn obs
  refine row_count_descent w (fun i => ∀ y, ¬ SameRow Q i o → BOScan Q e o F o i y →
    BZcSize Q e o j s d i y) ?_ hn x nn obs
  intro i hi earlier y ni read
  obtain ⟨b,first⟩ := (bo_sum_data w step).1 i hi ni
  obtain ⟨z,next⟩ := (bo_sum_data w twice).1 i hi ni
  obtain ⟨t,old⟩ := (bo_sum_data w out).1 i hi ni
  obtain ⟨h,shifted⟩ := (bo_sum_data w right).1 i hi ni
  have tb := bsp_diff_scan w step out rel read first old
  have hz := bsp_diff_scan w twice right (bze_shift w data out hp rel) first next shifted
  obtain ⟨k,th⟩ := (an_group w).reversible.toProbeSum.total t h
  have kz := defect_assoc w th hz tb
  have square : BOScan Q e o (BKStride Q e o F m) o i z :=
    bsx_scan (F:=BKStride Q e o (BKStride Q e o F p) p)
      (fun _ _ hit => be_square_pair w hp.1 hp.2.1 pp (fun _ _ v => v) hit) next
  obtain ⟨g,b',hg,zg,ug,size⟩ := bzc_stride w data hs sj hu hd hm (bzc_above w hp pm)
    (count_one w) save hi ni earlier square (be_self w (count_one w)) am_one_left
  obtain ⟨a',za,_⟩ := (an_group w).inverse z
  exact bzc_three w ee ve
    (bzc_room w hu uj hc rc hi (band i t hi ni old))
    (bzc_room w hu uj hc rc hi (bze_forward_part w out hs sj hc hp.1
      (bzc_above w hp (bo_inside w)) hi ni band shifted))
    ⟨g,b',hg,be_neg w za zg,ug,size⟩ th
    (defect_assoc w kz za ((rc_add_zero w am_refl).mpr am_refl))

#print axioms bze_diff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

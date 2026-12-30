import BCdPack
import BCdCover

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

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Reflect order on the signed scans using the sign of their difference. -/
theorem bcd_order (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (hx : Whole Q e o x) (hy : Whole Q e o y)
    (kx : am_mul Q e o k x u) (ky : am_mul Q e o k y v)
    (uv : Within Q e o u v) : Within Q e o x y := by
  obtain ⟨d,xd⟩ := (an_group w).reversible.onto x y
  obtain ⟨a,xa⟩ := (an_group w).reversible.onto x o
  have ad := az_rotate w (an_swap w xa) xd ((an_group w).reversible.toProbeSum.zero (ra_origin w) d).1
  rcases whole_add w (whole_neg w hx xa) hy ad with hd|⟨b,hb,bd⟩
  · exact ⟨d,hd,xd⟩
  have yb := defect_assoc w xd (an_swap w bd) ((an_group w).reversible.toProbeSum.zero (ra_origin w) x).2
  have vu := be_mono w hk ⟨b,hb,yb⟩ ky kx
  exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
    ((am_cancel w nk kx ky).mpr (count_bound_antisymm w uv vu))⟩

/-- All clearings disappear. At every endpoint, the signed increase
    multiplied by g dominates the total from unit entries at primes. -/
theorem bcd_bound (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hg : rc_count Q e o g)
    (good : BCdGood Q e o A B h G t g) (hn : rc_count Q e o n)
    (first : BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t G))) n x)
    (last : BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o G)))) n y)
    (unit : BOTotal Q e o (BODiv Q e o (BPgUnit Q e o t)) n a)
    (gx : am_mul Q e o g x u) (gy : am_mul Q e o g y v)
    (ua : IntrinsicSum Q u a z) : Within Q e o z v := by
  obtain ⟨l,hl,nl,cover⟩ := bcd_cover w hA hB hn
  obtain ⟨k,_,lg⟩ := cd_mul w hl hg
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have src := bnp_only w (bsp_rough_data w data ht nt)
  have dst := bnp_only w (bsp_rough_data w (bo_repeat_data w data) ht nt)
  have hx := bo_signed w (bo_sum_data w (bo_repeat_data w src)) first
  have hy := bo_signed w (bo_sum_data w (bo_repeat_data w dst)) last
  have ha := bo_signed w (bo_sum_data w (bo_repeat_data w (bpg_unit w ht))) unit
  have hz := whole_add w (whole_mul w (.inl hg) hx gx) ha ua
  have hv := whole_mul w (.inl hg) hy gy
  obtain ⟨r,lu,_⟩ := am_total w (cd_axis w hl) u
  obtain ⟨s,lv,_⟩ := am_total w (cd_axis w hl) v
  obtain ⟨b,la,_⟩ := am_total w (cd_axis w hl) a
  obtain ⟨q,lz,_⟩ := am_total w (cd_axis w hl) z
  exact bcd_order w hl nl hz hv lz lv (bcd_pack w hA hB mask path ht nt hg good hl lg
    hn cover first last unit (am_compose w lg gx lu) (am_compose w lg gy lv) la
    (ag_distrib w ua lu la lz))

#print axioms bcd_order
#print axioms bcd_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

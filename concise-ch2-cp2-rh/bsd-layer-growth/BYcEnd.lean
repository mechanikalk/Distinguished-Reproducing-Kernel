import BYcPeriod
import BYcCompare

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

/-- Read both comparisons at the last multiple of the same period
    square. No equality of auxiliary rows is presumed. -/
theorem byc_end (w : rw_marked Q e o f M D P) {R₀ : Prop}
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (hm : rc_count Q e o m)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (hb : rc_count Q e o b)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (hN : rc_count Q e o N) (hl : rc_count Q e o l) (cover : BACovers Q e o N l)
    (hv : rc_count Q e o v) (cap : Box Q e o z m)
    (kk : IntrinsicSum Q k k u) (vu : Within Q e o v u)
    (mm : IntrinsicSum Q m m j) (je : IntrinsicSum Q j e q)
    (tt : am_mul Q e o t t d) (db : am_mul Q e o d b N) (qd : am_mul Q e o q d r)
    (xy : am_mul Q e o x y s) (rs : Within Q e o r s)
    (pass : BYcPass Q e o A B h i t l b N z k v x y R₀) : R₀ := by
  obtain ⟨g,H,a,hg,_,path,_,scan,up,rate⟩ := pass
  have data := (bo_layer w (bu_data w (bu_law w hA hB hg)) path).2
  obtain ⟨c,read⟩ := byc_read w data hN hl cover
  obtain ⟨a',abs,fit⟩ := ben_slice_bound w data read
  have ca := be_extent w (byc_mono w data hl hN hN (bo_inside w) abs scan) fit
  obtain ⟨α,_,xk⟩ := cd_mul w hx hk
  obtain ⟨β,hβ,tm⟩ := cd_mul w ht hm
  obtain ⟨γ,_,ba⟩ := cd_mul w hβ (byc_pos w scan)
  obtain ⟨δ,tz,_⟩ := am_total w (cd_axis w ht) z
  obtain ⟨η,dc,_⟩ := am_total w (am_closed w tz (bx_box_axis w cap)) c
  rcases rate d δ α tt tz xk b N c η hb (bo_inside w) db (bo_inside w) read dc with le|done
  case inr => exact done
  have top := bk_upper w (bq_box_mul w (bq_box_mul w (be_self w ht) cap tz tm) ca dc ba)
  exact (byc_compare w ht nt hm hk nk hx hy (byc_pos w scan) hv kk vu mm je tt qd xy rs
    xk tm ba (within_trans w le top) up).elim

#print axioms byc_end
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

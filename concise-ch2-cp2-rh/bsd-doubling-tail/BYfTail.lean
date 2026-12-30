import BYfLower
import BDsAt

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

variable {E₀ : Prop}

/-- Charge every later spacing at most c n on the opposite side.
    The two scans end at x and n and use exactly the same summands. -/
theorem byf_tail (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hc : rc_count Q e o c) (hk : Whole Q e o k) (zk : IntrinsicSum Q z k o)
    (hn : rc_count Q e o n) (hx : rc_count Q e o x) (xn : Within Q e o x n)
    (early : BDsHigh Q e o F e n k c → E₀)
    (first : BOScan Q e o (BKAt Q e o F n) o x a)
    (last : BOScan Q e o (BKAt Q e o F n) o n b)
    (za : am_mul Q e o z a u) (zb : am_mul Q e o z b v)
    (nn : am_mul Q e o n n s) (cs : am_mul Q e o c s t)
    (vt : IntrinsicSum Q v t y) : E₀ ∨ Within Q e o u y := by
  have src := bk_at_data w data hn
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨p,hp,cn⟩ := cd_mul w hc hn
  obtain ⟨d,hd,xd⟩ := xn
  obtain ⟨r,_,pd⟩ := cd_mul w hp hd
  obtain ⟨g,vr⟩ := plus v r
  have step : E₀ ∨ Within Q e o u g := by
    refine rc_induct hd (fun j => ∀ m b v r g, IntrinsicSum Q x j m →
        BOScan Q e o (BKAt Q e o F n) o m b → am_mul Q e o z b v → am_mul Q e o p j r →
        IntrinsicSum Q v r g → E₀ ∨ Within Q e o u g) ?_ ?_ n b v r g xd last zb pd vr
    · intro j jo m b v r g xm scan zb pj vr
      have ab := bo_prefix w am_refl (fun i l u v hi ni _ => src.2.2 i l u v hi ni)
        first scan ((rc_add_zero w jo).mp xm)
      exact .inr ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans
        (am_congr w za zb am_refl ab) ((rc_add_zero w ((am_zero w pj).mpr (.inr jo))).mp vr))⟩
    intro j l hj ih jl m b v r g xl scan zb pl vr
    obtain ⟨i,xj⟩ := plus x j
    have hi := count_add w hx hj xj
    have im := defect_assoc w xj jl xl
    have hm := rc_succ hi im
    have nm := roc_live w hi im
    obtain ⟨a,old⟩ := bo_exists w src (rc_null am_refl) hi
    obtain ⟨v',za',_⟩ := am_total w (ad_axis w za) a
    obtain ⟨r',_,pj⟩ := cd_mul w hp hj
    obtain ⟨g',vr'⟩ := plus v' r'
    rcases ih i a v' r' g' xj old za' pj vr' with done|ug
    · exact .inl done
    obtain ⟨l',term⟩ := src.1 m hm nm
    obtain ⟨s',zs,_⟩ := am_total w (ad_axis w za) l'
    obtain ⟨t',kt,_⟩ := am_total w (am_star_axis w (whole_real w hk)) l'
    rcases bds_at w data hk hc (count_one w) hn hm nm (be_pos w hm nm) term kt cn with high|tp
    · exact .inl (early high)
    have vs := ag_distrib w (bk_next w src hi im old term scan) za' zs zb
    have back := ro_back w vs (ad_right w grp zk zs kt am_zero_left)
    have shift := ag_distrib w jl pj (am_one_right w (cd_axis w hp)) pl
    obtain ⟨h,vp⟩ := plus v p
    have vh := bds_harmonic_add w (bo_inside w) tp back vp
    exact .inr (within_trans w ug (bds_harmonic_add w vh (bo_inside w) vr'
      (defect_assoc w vp (an_swap w shift) vr)))
  rcases step with done|ug
  · exact .inl done
  exact .inr (within_trans w ug (bds_harmonic_add w (bo_inside w)
    (be_mono w hp ⟨x,hx,an_swap w xd⟩ pd (am_compose w cn nn cs)) vr vt))

#print axioms byf_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

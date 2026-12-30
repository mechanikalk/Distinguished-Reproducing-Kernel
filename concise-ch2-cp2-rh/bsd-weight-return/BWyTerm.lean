import BWyPay
import BWySum
import BWyError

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

/-- At each retained power use the next divisor scan on the same
    index, its successor in the column, and the matching omitted entry. -/
theorem bwy_term (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : IntrinsicSum Q i e j)
    (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hl : rc_count Q e o l)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (pa : rpow_at Q e o p k a) (pd : am_mul Q e o p a d)
    (dm : am_mul Q e o p d m) (dl : CountDvd Q e o d l) (ml : CountDvd Q e o m l)
    (ok : BSpAvoid Q e o t d) (dy : G d y)
    (left : BNpPart Q e o (BNpFlip Q o (BNpOnly Q e o (BSpRough Q e o t G))) l d u)
    (right : BNpPart Q e o (BNpFlip Q o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o G)))) l d v)
    (next : BNpPart Q e o (BNpFlip Q o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o G)))) l m c)
    (err : BWyError Q e o (BODiv Q e o G) r t l d g)
    (vv : IntrinsicSum Q v v s) (sg : IntrinsicSum Q s g b)
    (bc : IntrinsicSum Q b c z) : Within Q e o u z := by
  have orig := (bu_reading w hA hB mask).1
  have data := (bo_layer w orig path).2
  have out := bo_repeat_data w data
  have src := bnp_only w (bsp_rough_data w data ht nt)
  have dst := bnp_only w (bsp_rough_data w out ht nt)
  have pass := bo_more path ij
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨α,kα⟩ := plus k e
  obtain ⟨β,αβ⟩ := plus α e
  have pow := rpow_succ pa kα pd
  have more := rpow_succ pow αβ dm
  have nα := roc_live w (rpow_count pa) kα
  have nβ := roc_live w (rpow_count pow) αβ
  have hd := bmo_count w hp.1 pow
  have nd := bmo_live w hp.2.1 pow
  have hm := bmo_count w hp.1 more
  have nm := bmo_live w hp.2.1 more
  obtain ⟨δ,fp⟩ := orig.1 p hp.1 hp.2.1
  obtain ⟨η,au⟩ := out.1 a (bmo_count w hp.1 pa) (bmo_live w hp.2.1 pa)
  obtain ⟨x,dx⟩ := out.1 d hd nd
  obtain ⟨θ,mz⟩ := out.1 m hm nm
  obtain ⟨ξ,rb,hb⟩ := bmo_pow w hr.1 (rpow_count pa)
  obtain ⟨ρ,hρ,rr⟩ := cd_mul w hr.1 hr.1
  obtain ⟨σ,_,rrb⟩ := cd_mul w hρ hb
  obtain ⟨τ,_,rb'⟩ := cd_mul w hr.1 hb
  have rs := rpow_succ (rpow_succ rb kα rb') αβ (bhc_assoc w rr rb' rrb)
  obtain ⟨φ,sf⟩ := out.1 σ (bmo_count w hr.1 rs) (bmo_live w hr.2.1 rs)
  obtain ⟨χ,_,pp⟩ := cd_mul w hp.1 hp.1
  have eq := bpy_full w hA hB mask hp keep fp hr cut pp rr pass pa rb
    (am_compose w pp pd dm) rrb pd au dx mz sf
  have ux := bv_power w data hp pa pd au dy dx
  have box := be_column_box w hA hB ((bu_mask w hA hB).2 h mask).1 hp keep fp
  have yes := (bsp_avoid_mul w hp hd dm (ok p hp ⟨a,bmo_count w hp.1 pa,pd⟩)).mpr ok
  have first := bws_entry w src hd nd hl dl (.inl ⟨⟨p,α,hp,pow,nα⟩,.inr ⟨ok,dy⟩⟩) left
  have curr := bws_entry w dst hd nd hl dl (.inl ⟨⟨p,α,hp,pow,nα⟩,.inr ⟨ok,dx⟩⟩) right
  have last := bws_entry w dst hm nm hl ml (.inl ⟨⟨p,β,hp,more,nβ⟩,.inr ⟨yes,mz⟩⟩) next
  have paid := bwy_error_read w hA hB mask pass hr cut ht nt hl hp pow nα αβ dm rs sf ok ml err
  have hg := (bwy_error w hA hB mask pass hr cut ht nt hl).2 d g hd nd err
  obtain ⟨ψ,sc⟩ := plus s c
  exact bwy_pay w hd nd hl hp.1 hp.2.1 dm eq ux box
    (bnp_count w left) (bnp_count w right) (bnp_count w next) hg first curr last
    paid vv sc (bp_swap w sg bc sc)

#print axioms bwy_term
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

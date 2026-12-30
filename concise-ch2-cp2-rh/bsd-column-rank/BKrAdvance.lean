import BKrCredit
import BKrEdge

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

/-- Compare the same two adjacent powers on both columns.
    Here the omitted column is paid for by its preceding reading. -/
theorem bkr_advance (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (ij : IntrinsicSum Q i e j)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (ha : rc_count Q e o a) (as' : IntrinsicSum Q a e s)
    (good : BKrGood Q e o h G j a s t) (hl : rc_count Q e o l)
    (hp : CountPrime Q e o p) (pa : rpow_at Q e o p q a₁)
    (pd : am_mul Q e o p a₁ d) (dm : am_mul Q e o p d m)
    (Np : BUCount Q e o A B p N) (Nl : CountDvd Q e o N l)
    (ok : BSpAvoid Q e o t d) (yes : BSpAvoid Q e o t m)
    (dx : BODiv Q e o G d x) (mb : G m b) (mc : BODiv Q e o G m c)
    (old : BKrCredit Q e o A B G r t l d u) (new : BKrCredit Q e o A B G r t l m v)
    (pu : am_mul Q e o p u α) (lx : am_mul Q e o l x β)
    (ba : IntrinsicSum Q v β z) : Within Q e o z α ∧ IntrinsicSum Q x b c := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have orig := (bu_reading w hA hB mask).1
  have data := (bo_layer w orig path).2
  have out := bo_repeat_data w data
  have plus := (an_group w).reversible.toProbeSum.total
  have pass := bo_more path ij
  obtain ⟨δ,qδ⟩ := plus q e
  have pow := rpow_succ pa qδ pd
  have hd := bmo_count w hp.1 pow
  have nd := bmo_live w hp.2.1 pow
  obtain ⟨keep,large,_⟩ := good p hp (ok p hp ⟨a₁,bmo_count w hp.1 pa,pd⟩)
  obtain ⟨hN,nN⟩ := bkr_grid w Np
  obtain ⟨J,ep⟩ := plus e p
  obtain ⟨E,fp,NE⟩ := bu_prime w hp hN Np keep ep
  obtain ⟨η,au⟩ := out.1 a₁ (bmo_count w hp.1 pa) (bmo_live w hp.2.1 pa)
  obtain ⟨y,dy⟩ := data.1 d hd nd
  obtain ⟨ξ,rb,hb⟩ := bmo_pow w hr.1 (rpow_count pa)
  obtain ⟨ρ,hρ,rr⟩ := cd_mul w hr.1 hr.1
  obtain ⟨σ,_,rrb⟩ := cd_mul w hρ hb
  obtain ⟨τ,_,rb'⟩ := cd_mul w hr.1 hb
  have rt := rpow_succ rb qδ rb'
  obtain ⟨μ,δμ⟩ := plus δ e
  have ts := bhc_assoc w rr rb' rrb
  have rs := rpow_succ rt δμ ts
  obtain ⟨ν,tn⟩ := out.1 τ (bmo_count w hr.1 rt) (bmo_live w hr.2.1 rt)
  obtain ⟨φ,sf⟩ := out.1 σ (bmo_count w hr.1 rs) (bmo_live w hr.2.1 rs)
  obtain ⟨hν,_,_,ψ,jν,fψ⟩ := bpy_column w hA hB mask hr cut pass rt ts tn sf
  obtain ⟨κ,jj⟩ := plus j j
  obtain ⟨ω,ff⟩ := plus φ φ
  obtain ⟨ι,_,pν⟩ := cd_mul w hp.1 hν
  obtain ⟨θ,_,κν⟩ := cd_mul w (count_add w (rc_succ (bo_layer w orig path).1 ij)
    (rc_succ (bo_layer w orig path).1 ij) jj) hν
  have le := within_trans w (bds_harmonic_add w fψ fψ ff (ad_right w (an_group w) jj jν jν κν))
    (be_mono w hν (large κ jj) (aq_comm w κν (cd_axis w hν)) (aq_comm w pν (cd_axis w hν)))
  obtain ⟨χ,_,pp⟩ := cd_mul w hp.1 hp.1
  have eq := bpy_full w hA hB mask hp keep fp hr cut pp rr pass pa rb
    (am_compose w pp pd dm) rrb pd au dx mc sf
  have ux := bv_power w data hp pa pd au dy dx
  have xy := bv_power w data hp pow dm dx mb mc
  have box := be_column_box w hA hB hh hp keep fp
  have read := (bkr_credit w hA hB mask path hr cut ht nt ha as' good hl).2
  have hu := read d u hd nd old
  have hv := read m v (count_mul w hp.1 hd dm) (aq_live w dm hp.2.1 nd) new
  have pay := bkr_read w hA hB mask path hr cut ha as' good hl hp pow
    (roc_live w (rpow_count pa) qδ) dy rt tn Np Nl ok old
  have more := bkr_read w hA hB mask path hr cut ha as' good hl hp (rpow_succ pow δμ dm)
    (roc_live w (rpow_count pow) δμ) mb rs sf Np Nl yes new
  exact ⟨bkr_edge w hp.1 hN nN hl dm eq ux xy box ep NE ff pν le pay more pu lx ba
    hu hv (out.2.1 d x hd nd dx),xy⟩

#print axioms bkr_advance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

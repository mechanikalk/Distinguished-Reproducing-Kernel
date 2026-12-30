import BCdCredit
import BCdEdge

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

/-- Use two adjacent powers of the given prime and the forced zero
    column at two. The latter pays a nonnegative remainder. -/
theorem bcd_advance (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hg : rc_count Q e o g) (good : BCdGood Q e o A B h G t g)
    (hl : rc_count Q e o l) (lg : am_mul Q e o l g k)
    (hp : CountPrime Q e o p) (pa : rpow_at Q e o p q a)
    (pd : am_mul Q e o p a d) (dm : am_mul Q e o p d m)
    (Np : BUCount Q e o A B p N) (Nl : CountDvd Q e o N l)
    (ok : BSpAvoid Q e o t d) (yes : BSpAvoid Q e o t m)
    (dx : BODiv Q e o G d x) (mb : G m b) (mc : BODiv Q e o G m c)
    (old : BCdCredit Q e o A B G t l k d u) (new : BCdCredit Q e o A B G t l k m v)
    (pu : am_mul Q e o p u α) (kx : am_mul Q e o k x β)
    (ba : IntrinsicSum Q β α z) : Within Q e o v z ∧ IntrinsicSum Q x b c := by
  obtain ⟨hh,⟨r,_,hr,cut⟩,_⟩ := (bu_mask w hA hB).2 h mask
  have orig := (bu_reading w hA hB mask).1
  have data := (bo_layer w orig path).2
  have out := bo_repeat_data w data
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,ij⟩ := plus i e
  have pass := bo_more path ij
  obtain ⟨δ,qδ⟩ := plus q e
  have pow := rpow_succ pa qδ pd
  have hd := bmo_count w hp.1 pow
  have nd := bmo_live w hp.2.1 pow
  obtain ⟨keep,grids⟩ := good p hp (ok p hp ⟨a,bmo_count w hp.1 pa,pd⟩)
  obtain ⟨hN,nN,_⟩ := grids N Np
  obtain ⟨J,ep⟩ := plus e p
  obtain ⟨E,fp,NE⟩ := bu_prime w hp hN Np keep ep
  obtain ⟨η,au⟩ := out.1 a (bmo_count w hp.1 pa) (bmo_live w hp.2.1 pa)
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
  have pos := (bpy_column w hA hB mask hr cut pass rt ts tn sf).2.1
  obtain ⟨χ,_,pp⟩ := cd_mul w hp.1 hp.1
  have eq := bpy_full w hA hB mask hp keep fp hr cut pp rr pass pa rb
    (am_compose w pp pd dm) rrb pd au dx mc sf
  have ux := bv_power w data hp pa pd au dy dx
  have xy := bv_power w data hp pow dm dx mb mc
  have box := be_column_box w hA hB hh hp keep fp
  have read := (bcd_credit w hA hB data ht nt hg good hl lg).2
  have hu := read d u hd nd old
  have hv := read m v (count_mul w hp.1 hd dm) (aq_live w dm hp.2.1 nd) new
  obtain ⟨s,ι,γ,θ,ys,la,UA,NC,kU⟩ := bcd_read w hA hB data hg good hl lg hp pa pd dy Np Nl ok old
  obtain ⟨T,κ,ψ,ω,bT,ld,VB,ND,kV⟩ := bcd_read w hA hB data hg good hl lg hp pow dm mb Np Nl yes new
  exact ⟨bcd_edge w hp.1 hN nN hl (count_mul w hl hg lg) pos pd dm eq ux xy box ep NE
    ys bT la ld UA VB NC ND kU kV pu kx ba hu hv (out.2.1 d x hd nd dx),xy⟩

#print axioms bcd_advance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

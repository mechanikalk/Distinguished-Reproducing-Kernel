import BKrBand
import BSpLayer
import BSzDivCount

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

/-- The lower bound is nonnegative even at small endpoints. -/
theorem bkr_increase (w : rw_marked Q e o f M D P) (data : BOData Q e o G) (out : BOData Q e o H)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (band : BKrBand Q e o G H t g k) (hn : rc_count Q e o n)
    (first : BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t G))) n x)
    (last : BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o H)))) n y) : Within Q e o x y := by
  have src := bnp_only w (bsp_rough_data w data ht nt)
  have dst := bnp_only w (bsp_rough_data w (bo_repeat_data w out) ht nt)
  have hx := bo_signed w (bo_sum_data w (bo_repeat_data w src)) first
  have hy := bo_signed w (bo_sum_data w (bo_repeat_data w dst)) last
  obtain ⟨p,unit⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w (bpg_unit w ht)))
    (rc_null am_refl) hn
  have hp := bsz_div_scan w (fun _ _ _ _ => bsz_div_scan w
    (fun _ _ _ _ => bsz_div_scan w (bpg_pos w))) unit
  obtain ⟨u,gx,_⟩ := am_total w (cd_axis w hg) x
  obtain ⟨v,gy,_⟩ := am_total w (cd_axis w hg) y
  obtain ⟨z,up⟩ := (an_group w).reversible.toProbeSum.total u p
  exact bcd_order w hg ng hx hy gx gy (within_trans w ⟨p,hp,up⟩
    ((band n x y p hn first last unit).1 u v z gx gy up))

/-- Compare G with the successor of H, where H is any layer
    obtained by further passes starting at G, including G itself. -/
def BKrRange (Q : X → X → Prop) (e o : X) (G H : X → X → Prop) : Prop :=
  ∃ g k s, rc_count Q e o g ∧ ¬ SameRow Q g o ∧ rc_count Q e o k ∧ ¬ SameRow Q k o ∧
      rc_count Q e o s ∧ ¬ SameRow Q s o ∧
      ∀ t, rc_count Q e o t → ¬ SameRow Q t o → CountDvd Q e o s t →
        BKrBand Q e o G H t g k ∧
        (∀ k, rc_count Q e o k → ∃ b, rc_count Q e o b ∧
      ∀ n x y u z p, rc_count Q e o n → Within Q e o b n →
        BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t G))) n x →
        BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o H)))) n y →
        am_mul Q e o n n u → am_mul Q e o k u z → IntrinsicSum Q x z p → Within Q e o p y)

def BKrAcross (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    ∀ j H, BORepeat Q e o G j H → BKrRange Q e o G H

/-- Enlarge the exclusion once. The earlier lower estimate survives,
    and the upper multipliers add because the two steps charge exactly
    the same prime unit total at every endpoint. -/
theorem bkr_extend (w : rw_marked Q e o f M D P) (data : BOData Q e o H)
    (old : BKrRange Q e o G H) (next : BKrRange Q e o (BODiv Q e o H) (BODiv Q e o H)) :
    BKrRange Q e o G (BODiv Q e o H) := by
  obtain ⟨g,k,s,hg,ng,hk,nk,hs,ns,first⟩ := old
  obtain ⟨f',l,r,hf,nf,hl,_,hr,nr,last⟩ := next
  obtain ⟨a,ha,sr⟩ := cd_mul w hs hr
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨c,kl⟩ := plus k l
  have nc := (ro_rise w (roc_nonnegative w hl) ⟨roc_nonnegative w hk,nk⟩ (an_swap w kl)).2
  refine ⟨g,c,a,hg,ng,count_add w hk hl kl,nc,ha,aq_live w sr ns nr,?_⟩
  intro t ht nt at'
  obtain ⟨left,grow⟩ := first t ht nt (cd_trans w ⟨r,hr,sr⟩ at')
  have right := (last t ht nt (cd_trans w ⟨s,hs,aq_comm w sr (cd_axis w hr)⟩ at')).1
  have mid := bo_sum_data w (bo_repeat_data w
    (bnp_only w (bsp_rough_data w (bo_repeat_data w data) ht nt)))
  have ho : rc_count Q e o o := rc_null am_refl
  constructor
  · intro n x y p hn xx yy unit
    obtain ⟨z,zz⟩ := bo_exists w mid ho hn
    obtain ⟨low,high⟩ := left n x z p hn xx zz unit
    constructor
    · intro u v q gx gy up
      obtain ⟨a',gz,_⟩ := am_total w (cd_axis w hg) z
      have zy := bkr_increase w (bo_repeat_data w data) (bo_repeat_data w data) ht nt hf nf right hn zz yy
      exact within_trans w (low u a' q gx gz up) (be_mono w hg zy gz gy)
    intro u q cp xu
    obtain ⟨b,kp,_⟩ := am_total w (cd_axis w hk) p
    obtain ⟨d,lp,_⟩ := am_total w (cd_axis w hl) p
    obtain ⟨j,xb⟩ := plus x b
    obtain ⟨i,zd⟩ := plus z d
    exact within_trans w ((right n z y p hn zz yy unit).2 d i lp zd)
      (bds_harmonic_add w (high b j kp xb) (bo_inside w) zd
        (defect_assoc w xb (ad_right w (an_group w) kl kp lp cp) xu))
  intro m hm
  obtain ⟨b,hb,late⟩ := grow m hm
  refine ⟨b,hb,?_⟩
  intro n x y u z p hn bn xx yy sq mu xz
  obtain ⟨v,vv⟩ := bo_exists w mid ho hn
  exact within_trans w (late n x v u z p hn bn xx vv sq mu xz)
    (bkr_increase w (bo_repeat_data w data) (bo_repeat_data w data) ht nt hf nf right hn vv yy)

theorem bkr_across (w : rw_marked Q e o f M D P) (bounds : BKrBounds Q e o) :
    BKrAcross Q e o := by
  intro A B h hA hB mask nh i G path j H walk
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  refine (walk (fun b V => BORepeat Q e o G b V ∧ BKrRange Q e o G V)
    (fun a ao => ⟨bo_begin ao,bounds A B h hA hB mask nh i G path⟩) ?_).2
  rintro a b V ⟨before,range⟩ ab
  obtain ⟨l,ib⟩ := (an_group w).reversible.toProbeSum.total i b
  have step := bo_more before ab
  exact ⟨step,bkr_extend w (bo_layer w data before).2 range
    (bounds A B h hA hB mask nh l _ (bsp_join w path step ib))⟩

#print axioms bkr_increase
#print axioms BKrRange
#print axioms BKrAcross
#print axioms bkr_extend
#print axioms bkr_across
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

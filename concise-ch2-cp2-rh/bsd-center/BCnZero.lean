import BCnMix
import BCnSum
import BCnVolume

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- The weighted sum is taken with the actual signs, and with a new
    clearing count allowed at each endpoint. -/
def BCnZero (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o → ∃ b, rc_count Q e o b ∧
    ∀ n l v y, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      rc_count Q e o l → ¬ SameRow Q l o → BCnCovers Q e o n l →
      BOScan Q e o (BCnPart Q e o G l) o n v → am_mul Q e o m v y → Box Q e o y l

theorem bcn_whole (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (mass : BOScan Q e o (BCnPart Q e o G l) o n v) :
    Whole Q e o v := by
  refine mass (fun _ v => Whole Q e o v) (fun _ _ _ vo => .inl (rc_null vo)) ?_
  intro i d a b hi ih id' step
  have hd := rc_succ hi id'
  obtain ⟨_,s,⟨_,_,_,_,q,y,_,_,_,_,hq,_,dy,qy⟩,as'⟩ :=
    step.resolve_right (fun no => no.1 (cd_zero w hd am_refl))
  exact whole_add w ih (whole_mul w (.inl hq) (bo_signed w (bo_sum_data w data) dy) qy) as'

variable {f₁ F₁ : X}

/-- Remove the factor 2C(n) using n³ ≤ 6C(n). The multiplication
    by twelve is on the test magnitude only. -/
theorem bcn_normalize (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e f₁)
    (four : am_mul Q e o d d p) (twelve : am_mul Q e o p f₁ F₁)
    (hm : rc_count Q e o m) (Fm : am_mul Q e o F₁ m k)
    (hl : rc_count Q e o l) (hv : Whole Q e o v)
    (hb : rc_count Q e o b) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (wt : am_mul Q e o f₁ b q) (tq : Within Q e o t q)
    (lt : am_mul Q e o l t j) (jj : IntrinsicSum Q j j z)
    (kb : am_mul Q e o k b r) (rv : am_mul Q e o r v y)
    (mv : am_mul Q e o m v x) (uu : IntrinsicSum Q z z u)
    (small : Box Q e o y u) : Box Q e o x l := by
  have hd := rc_succ (count_one w) two
  have hf := rc_succ hd three
  have hp := count_mul w hd hd four
  have hq := count_mul w hf hb wt
  have nq : ¬ SameRow Q q o := by
    rintro qo
    obtain ⟨g,hg,tg⟩ := tq
    exact nt (ro_proper w (roc_nonnegative w ht) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl qo).mp tg)).1
  obtain ⟨R,hR,pq⟩ := cd_mul w hp hq
  have nR := aq_live w pq (aq_live w four (ri_two_live w two) (ri_two_live w two)) nq
  obtain ⟨U,_,lR⟩ := cd_mul w hl hR
  obtain ⟨i,_,lq⟩ := cd_mul w hl hq
  have uU := be_mono w hp (be_mono w hl tq lt lq) (bcn_four w two four jj uu)
    (packet_commute w lq pq lR)
  obtain ⟨g,_,mb⟩ := cd_mul w hm hb
  have Fb := am_compose w twelve wt pq
  have Xb := packet_commute w Fb mb (bhc_assoc w Fm mb kb)
  have Rm := aq_comm w Xb (cd_axis w hR)
  exact be_drop w hR nR hl (whole_mul w (.inl hm) hv mv)
    (bhc_assoc w Rm mv rv) (aq_comm w lR (cd_axis w hR)) (be_extent w uU small)

#print axioms BCnZero
#print axioms bcn_whole
#print axioms bcn_normalize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

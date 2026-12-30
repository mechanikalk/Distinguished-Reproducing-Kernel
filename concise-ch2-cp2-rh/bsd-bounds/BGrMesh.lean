import BGrCenter
import BGrBrackets
import BGrBracketSize
import BGrScale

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

/-- Read the original totals only at multiples of a power d of p
    satisfying d² ≤ n ≤ c d². Both c and the magnification are fixed
    before the threshold is chosen. -/
def BGrMesh (Q : X → X → Prop) (e o p : X) (G : X → X → Prop) : Prop :=
  ∀ l c, rc_count Q e o l → ¬ SameRow Q l o → rc_count Q e o c →
    ∃ s, rc_count Q e o s ∧ ∀ n i d r t, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o s n → rpow_at Q e o p i d → CountDvd Q e o d n →
      am_mul Q e o d d r → am_mul Q e o c r t → Within Q e o r n →
      Within Q e o n t → BGrTest Q e o G l n

theorem bgr_restrict (thin : BOThin Q e o G) : BGrMesh Q e o p G := by
  intro l c hl nl _
  obtain ⟨s,hs,all⟩ := thin l hl nl
  refine ⟨s,hs,?_⟩
  intro n _ _ _ _ hn nn sn _ _ _ _ _ _ v y r
  exact all n v y r hn nn sn

/-- A multiple on each side in the band suffices. They have the same
    divisor d, chosen at n and allowed to grow with n. -/
theorem bgr_between (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hK : rc_count Q e o E) (linear : BGrLinear Q e o E G)
    (hm : rc_count Q e o m) (mk : am_mul Q e o m E a) (na : ¬ SameRow Q a o)
    (aa : IntrinsicSum Q a a A) (AA : IntrinsicSum Q A A B)
    (mm : IntrinsicSum Q m m i) (ii : IntrinsicSum Q i i j) (jj : IntrinsicSum Q j j l)
    (hn : rc_count Q e o n) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dd : am_mul Q e o d d r) (br : am_mul Q e o B r q) (qn : Within Q e o q n)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (ss : IntrinsicSum Q s s S)
    (sn : Within Q e o S n)
    (hit : ∀ x, rc_count Q e o x → ¬ SameRow Q x o → Within Q e o s x →
      CountDvd Q e o d x → Within Q e o r x →
      ∀ t, IntrinsicSum Q n n t → Within Q e o x t → BGrTest Q e o G l x) :
    BGrTest Q e o G m n := by
  have plus := (an_group w).reversible.toProbeSum.total
  have ha := count_mul w hm hK mk
  have hA := count_add w ha ha aa
  have hr := count_mul w hd hd dd
  have size := bgr_bracket_size w ha na aa AA hd nd dd br qn
  obtain ⟨b,c,v,y,hb,hc,hv,hy,vd,yd,bv,ny,db,dc⟩ := bgr_brackets w hn hd nd size.1
  obtain ⟨t,nt⟩ := plus n n
  obtain ⟨R,rr⟩ := plus r r
  have bn : Within Q e o b n := ⟨v,hv,bv⟩
  have nc : Within Q e o n c := ⟨y,hy,ny⟩
  have bt := within_trans w bn ⟨n,hn,nt⟩
  have ct := bds_harmonic_add w (bo_inside w) (within_trans w yd size.1) ny nt
  obtain ⟨u,_,ar⟩ := cd_mul w hA hr
  have ru := be_mono w hr (within_trans w (be_pos w ha na) ⟨a,ha,aa⟩)
    (am_one_right w (cd_axis w hr)) (aq_comm w ar (cd_axis w hr))
  have Rn := within_trans w (bds_harmonic_add w ru ru rr (ad_right w (an_group w) AA ar ar br)) qn
  have rb := size.2 v b r R hv vd bv hr rr Rn
  have sb := size.2 v b s S hv vd bv hs ss sn
  have live : ∀ x, Within Q e o s x → ¬ SameRow Q x o := by
    rintro x ⟨z,hz,sz⟩ xo
    exact ns (ro_proper w (roc_nonnegative w hs) (roc_nonnegative w hz)
      ((ag_rows w am_refl am_refl xo).mp sz)).1
  have bc := within_trans w bn nc
  have sc := within_trans w sb bc
  exact bgr_center w data hK linear hm mk aa AA mm ii jj hn nt hd dd br qn hb bt hc ct
    hv vd bv hy yd ny (hit b hb (live b sb) sb db rb t nt bt)
    (hit c hc (live c sc) sc dc (within_trans w rb bc) t nt ct)

#print axioms BGrMesh
#print axioms bgr_restrict
#print axioms bgr_between
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

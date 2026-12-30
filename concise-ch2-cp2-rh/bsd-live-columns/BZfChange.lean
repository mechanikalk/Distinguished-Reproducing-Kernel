import BZfLift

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

/-- Compare a single filtered total with its source. Only the next
    two strides are charged, at p times each of their magnitudes. -/
theorem bzf_change (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (hp : CountPrime Q e o p)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hm : rc_count Q e o m) (pm : am_mul Q e o p m a) (aa : IntrinsicSum Q a a b)
    (init : BZfInitial Q e o p F G)
    (first : ∀ y, BKAt Q e o F n p y → Box Q e o y m)
    (second : ∀ z, BKAt Q e o (BKStride Q e o F p) n p z → Box Q e o z m)
    (left : BOTotal Q e o F n x) (right : BOTotal Q e o G n t) :
    ∃ g, IntrinsicSum Q t g x ∧ Box Q e o g b := by
  have ha := count_mul w hp.1 hm pm
  rcases init with agree|⟨u,bound,rel⟩
  · have xt := (bo_total_iff w data out).mpr agree n _ _ hn nn left right
    exact ⟨o,(rc_add_zero w am_refl).mpr (am_rev xt),o,rc_null am_refl,
      ⟨b,count_add w ha ha aa,((an_group w).reversible.toProbeSum.zero (ra_origin w) b).1⟩,
      .inl am_refl⟩
  obtain ⟨y,fy⟩ := (bk_at_data w data hn).1 p hp.1 hp.2.1
  obtain ⟨z,fz⟩ := (bk_at_data w (bk_stride w data hp.1 hp.2.1) hn).1 p hp.1 hp.2.1
  obtain ⟨l,r,s,pz,uy,xl,tr⟩ :=
    be_total w data out hp.1 hp.2.1 (be_integer w bound) rel hn nn left fy fz right
  obtain ⟨g,tg⟩ := (an_group w).reversible.onto t x
  have pp : Box Q e o p p := ⟨p,hp.1,bo_inside w,.inl am_refl⟩
  exact ⟨g,tg,bq_box_diff w (bq_box_mul w bound (first _ fy) uy pm)
    (bq_box_mul w pp (second _ fz) pz pm) (an_swap w (az_difference w xl tr tg)) aa⟩

/-- Cost at the current row together with the remaining stride bounds.
    The difference in the first conjunct is taken at the original endpoint. -/
def BZfGap (Q : X → X → Prop) (e o n p r x b : X) (V : X → X → Prop) : Prop :=
  (∀ t, BOTotal Q e o V n t → ∃ g, IntrinsicSum Q t g x ∧ Box Q e o g b) ∧
  ∀ d H y, BZfStride Q e o p V d H → Smaller Q e o d r →
    BKAt Q e o H n p y → Box Q e o y b

theorem bzf_gap (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (hp : CountPrime Q e o p)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hm : rc_count Q e o m) (pm : am_mul Q e o p m a) (aa : IntrinsicSum Q a a b)
    (mb : IntrinsicSum Q m b c) (hr : rc_count Q e o r) (rl : IntrinsicSum Q r e l)
    (init : BZfInitial Q e o p F G) (left : BOTotal Q e o F n x)
    (cap : ∀ d H y, BZfStride Q e o p F d H → Within Q e o d l →
      BKAt Q e o H n p y → Box Q e o y m) :
    BZfGap Q e o n p r x c G := by
  have hl := rc_succ hr rl
  have ol : Within Q e o o l :=
    ⟨l,hl,((an_group w).reversible.toProbeSum.zero (ra_origin w) l).1⟩
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have el : Within Q e o e l := ⟨r,hr,an_swap w rl⟩
  constructor
  · intro t right
    obtain ⟨g,tg,gb⟩ := bzf_change w data out hp hn nn hm pm aa init
      (fun y => cap _ _ y (bzf_begin am_refl) ol)
      (fun z => cap _ _ z (bzf_more (bzf_begin am_refl) oe) el) left right
    exact ⟨g,tg,be_extent w ⟨m,hm,an_swap w mb⟩ gb⟩
  intro d S y path dr total
  obtain ⟨q,dq⟩ := (an_group w).reversible.toProbeSum.total d e
  obtain ⟨s,qs⟩ := (an_group w).reversible.toProbeSum.total q e
  have qr := bcv_less w dr dq
  have ql := within_trans w qr (show Within Q e o r l from ⟨e,count_one w,rl⟩)
  have sl := bds_harmonic_add w qr (bo_inside w) qs rl
  obtain ⟨post,T,walk,pre,rel⟩ := bzf_lift w data out hp init (bzf_more path dq)
  obtain ⟨z,obs⟩ := (bo_sum_data w (bo_sum_data w pre)).1 n hn nn
  obtain ⟨g,yg,gb⟩ := bzf_change w pre post hp hn nn hm pm aa rel
    (fun v => cap _ _ v walk ql) (fun v => cap _ _ v (bzf_more walk qs) sl) obs total
  obtain ⟨_,V,prior,source,_⟩ := bzf_lift w data out hp init path
  have first := bzf_more prior dq
  have eq := bzf_same w data hp walk first am_refl
  have rd := bdr_total w (bk_stride w source hp.1 hp.2.1) eq obs
  exact bq_box_diff w (cap _ _ z prior (within_trans w (show Within Q e o d q from
    ⟨e,count_one w,dq⟩) ql) rd) gb yg mb

#print axioms bzf_change
#print axioms BZfGap
#print axioms bzf_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import BWnForward
import BWnBudget
import BWnPrice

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

/-- Both directions of a divisor pass use the same quotient costs.
    The finitely many small quotients contribute at most n times one
    fixed bound, which the root eventually covers. -/
theorem bwn_transfer (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (out : BOData Q e o G)
    (recover : ∀ n k (R : X → X → Prop) s v x, rc_count Q e o n → ¬ SameRow Q n o →
      rc_count Q e o k →
      (∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n → R i y →
        rc_count Q e o y ∧ ∀ v x, BOScan Q e o (BKStride Q e o F i) o n v →
          am_mul Q e o k v x → Box Q e o x y) →
      BOScan Q e o R o n s → BOScan Q e o G o n v → am_mul Q e o k v x → Box Q e o x s)
    (slope : BWnSlope Q e o F) : BWnSlope Q e o G := by
  intro m hm nm
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨p,hp,_,budget⟩ := bwn_budget w
  obtain ⟨d,pd⟩ := plus p e
  have hd := rc_succ hp pd
  have nd := roc_live w hp pd
  obtain ⟨k,hk,dm⟩ := cd_mul w hd hm
  obtain ⟨b,hb,late⟩ := slope k hk (aq_live w dm nd nm)
  obtain ⟨c,hc,early⟩ := bcr_finite w data hk hb
  obtain ⟨l,hl,cc⟩ := cd_mul w hc hc
  refine ⟨l,hl,?_⟩
  intro n r v x y hn nn ln root scan mv nr
  have cr := root.2.2 c l hc cc ln
  have hy := count_mul w hn root.1 nr
  obtain ⟨a,_,py⟩ := cd_mul w hp hy
  obtain ⟨t,_,dy⟩ := cd_mul w hd hy
  obtain ⟨u,dx,_⟩ := am_total w (cd_axis w hd) x
  obtain ⟨g,_,nc⟩ := cd_mul w hn hc
  have prices := bwn_cost_data w hn
  obtain ⟨s,paid⟩ := bo_exists w prices (rc_null am_refl) hn
  obtain ⟨z,sg⟩ := plus s g
  have se := am_one_right w (am_star_axis w (whole_real w (bo_signed w prices paid)))
  have all := biv_scan w prices (count_one w) hc paid se nc sg
  have zt := bds_harmonic_add w (budget n r y a s hn root nr py paid)
    (be_mono w hn cr nc nr) sg (ad_right w grp pd py am_one_left dy)
  refine be_drop w hd nd hy (whole_mul w (.inl hm) (bo_signed w out scan) mv) dx dy
    (be_extent w zt (recover n k _ z v u hn nn hk ?_ all scan (am_compose w dm mv dx)))
  rintro i h hi ni _ ⟨a',b',ia,ab,bh⟩
  exact bwn_price w data hn hi ni hc hb early late ia ab bh

/-- The first-sum comparison at n times its root is unchanged by
    any number of divisor passes. -/
theorem bwn_same (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (path : BORepeat Q e o F i G) : BWnSlope Q e o F ↔ BWnSlope Q e o G := by
  refine (path (fun _ H => BOData Q e o H ∧ (BWnSlope Q e o F ↔ BWnSlope Q e o H))
    (fun _ _ => ⟨data,Iff.rfl⟩) ?_).2
  rintro _ _ _ ⟨src,eq⟩ _
  have out := bo_repeat_data w src
  exact ⟨out,eq.trans ⟨bwn_transfer w src out (fun _ _ _ _ _ _ => bwn_forward w src),
    bwn_transfer w out src (fun _ _ _ _ _ _ => bwn_inverse w src)⟩⟩

#print axioms bwn_transfer
#print axioms bwn_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

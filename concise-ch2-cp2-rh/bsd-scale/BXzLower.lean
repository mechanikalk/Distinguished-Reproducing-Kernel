import BXzPrefix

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

theorem bxz_next (w : rw_marked Q e o f M D P)
    (lower : ∀ i u, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      F i u → Within Q e o e u)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (read : BODiv Q e o F n x) : Within Q e o e x := by
  obtain ⟨a,u,_,prev,step,hit⟩ := (bo_cases read).resolve_left (fun z => nn z.1)
  obtain ⟨_,v,nv,uv⟩ := hit.resolve_right (fun no => no.1 (cd_self w hn))
  have hu : rc_count Q e o u := by
    refine prev (fun b y => Within Q e o b n → rc_count Q e o y)
      (fun _ _ _ yo _ => rc_null yo) ?_ ⟨e,count_one w,step⟩
    rintro b c y z hb ih bc move le
    have hy := ih (within_trans w ⟨e,count_one w,bc⟩ le)
    rcases move with ⟨_,r,cr,yr⟩|⟨_,yz⟩
    · obtain ⟨l,hl,el⟩ := lower c r (rc_succ hb bc) (roc_live w hb bc) le cr
      exact count_add w hy (count_add w (count_one w) hl el) yr
    exact count_move w hy yz
  exact within_trans w (lower n v hn nn (bo_inside w) nv) ⟨u,hu,an_swap w uv⟩

/-- One and the same covered prefix works at every positive depth. -/
theorem bxz_lower (w : rw_marked Q e o f M D P)
    (law : BULaw Q e o (BULocal Q e o A B h))
    (cover : BACovers Q e o n h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    ∀ m u, rc_count Q e o m → ¬ SameRow Q m o → Within Q e o m n →
      BODiv Q e o G m u → Within Q e o e u := by
  refine path (fun _ H => ∀ m u, rc_count Q e o m → ¬ SameRow Q m o → Within Q e o m n →
    BODiv Q e o H m u → Within Q e o e u) ?_ ?_
  · intro _ _ m u hm nm mn read
    have first := bxz_prefix_div w law hm nm (fun d hd nd dm =>
      cover d hd nd (within_trans w dm mn))
    have eq := (bo_repeat_data w (bu_data w law)).2.2 m m e u hm nm am_refl first read
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩
  intro _ _ H ih _ m u hm nm mn read
  exact bxz_next w (fun l z hl nl lm => ih l z hl nl (within_trans w lm mn)) hm nm read

theorem bxz_scan (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (out : BOData Q e o G)
    (le : ∀ i u v, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      F i u → G i v → Within Q e o u v)
    (hn : rc_count Q e o n)
    (left : BOScan Q e o F o n x) (right : BOScan Q e o G o n y) : Within Q e o x y := by
  refine rc_induct hn (fun i => ∀ u v, Within Q e o i n → BOScan Q e o F o i u →
    BOScan Q e o G o i v → Within Q e o u v) ?_ ?_ x y (bo_inside w) left right
  · intro i io u v _ iu iv
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_trans (bk_empty w io iu) (am_rev (bk_empty w io iv)))⟩
  intro i j hi ih ij u v jn ju jv
  have hj := rc_succ hi ij
  have nj := roc_live w hi ij
  obtain ⟨r,ir⟩ := bo_exists w src (rc_null am_refl) hi
  obtain ⟨s,is'⟩ := bo_exists w out (rc_null am_refl) hi
  obtain ⟨a,ja⟩ := src.1 j hj nj
  obtain ⟨b,jb⟩ := out.1 j hj nj
  exact bds_harmonic_add w (ih r s (within_trans w ⟨e,count_one w,ij⟩ jn) ir is')
    (le j a b hj nj jn ja jb) (bk_next w src hi ij ir ja ju) (bk_next w out hi ij is' jb jv)

#print axioms bxz_next
#print axioms bxz_lower
#print axioms bxz_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

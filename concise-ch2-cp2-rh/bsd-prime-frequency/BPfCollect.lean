import BEnReturn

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

/-- Compare three readings with a constant allowance, all through
    the very same endpoint. -/
theorem bpf_collect (w : rw_marked Q e o f M D P)
    (mid : BOData Q e o G) (out : BOData Q e o H) (hr : rc_count Q e o r)
    (test : ∀ a b c d i j, rc_count Q e o a → ¬ SameRow Q a o → Within Q e o a n →
      F a b → G a c → H a d → IntrinsicSum Q b c i → IntrinsicSum Q r d j →
      Within Q e o i j)
    (left : BOScan Q e o F o n x) (right : BOScan Q e o G o n y)
    (last : BOScan Q e o H o n z) (rn : am_mul Q e o r n p)
    (xy : IntrinsicSum Q x y u) (pz : IntrinsicSum Q p z v) :
    Within Q e o u v := by
  have plus := (an_group w).reversible.toProbeSum.total
  have ho : rc_count Q e o o := rc_null am_refl
  refine left (fun a b => Within Q e o a n → ∀ c d h i j, BOScan Q e o G o a c →
    BOScan Q e o H o a d → am_mul Q e o r a h →
    IntrinsicSum Q b c i → IntrinsicSum Q h d j → Within Q e o i j)
    ?_ ?_ (bo_inside w) y z p u v right last rn xy pz
  · intro a b ao bo _ c d h i j sc sd ra bc hd
    have ib := am_rev ((rc_add_zero w (bk_empty w ao sc)).mp bc)
    have hj := (rc_add_zero w (bk_empty w ao sd)).mp hd
    exact ⟨o,ho,(rc_add_zero w am_refl).mpr (am_trans (am_trans ib bo)
      (am_trans (am_rev ((am_zero w ra).mpr (.inr ao))) hj))⟩
  intro a A b B ha ih step inc An C D L U V sc sd rA BC LD
  have hA := rc_succ ha step
  have nA := roc_live w ha step
  obtain ⟨_,x,ax,bx⟩ := inc.resolve_right (fun no => no.1 (cd_zero w hA am_refl))
  obtain ⟨y,ay⟩ := mid.1 A hA nA
  obtain ⟨z,az⟩ := out.1 A hA nA
  obtain ⟨c,old⟩ := bo_exists w mid ho ha
  obtain ⟨d,prev⟩ := bo_exists w out ho ha
  obtain ⟨h,_,ra⟩ := cd_mul w hr ha
  obtain ⟨i,bc⟩ := plus b c
  obtain ⟨j,hd⟩ := plus h d
  obtain ⟨l,xy⟩ := plus x y
  obtain ⟨k,rz⟩ := plus r z
  have ij := ih (within_trans w ⟨e,count_one w,step⟩ An) c d h i j old prev ra bc hd
  have hl := ag_distrib w step ra (am_one_right w (cd_axis w hr)) rA
  exact bds_harmonic_add w ij (test A x y z l k hA nA An ax ay az xy rz)
    (bp_grid w bx (bk_next w mid ha step old ay sc) BC bc xy)
    (bp_grid w hl (bk_next w out ha step prev az sd) LD hd rz)

/-- The two-reading case uses an empty second summand. -/
theorem bpf_allow (w : rw_marked Q e o f M D P)
    (out : BOData Q e o H) (hr : rc_count Q e o r)
    (test : ∀ a b d j, rc_count Q e o a → ¬ SameRow Q a o → Within Q e o a n →
      F a b → H a d → IntrinsicSum Q r d j → Within Q e o b j)
    (left : BOScan Q e o F o n x) (last : BOScan Q e o H o n z)
    (rn : am_mul Q e o r n p) (pz : IntrinsicSum Q p z v) : Within Q e o x v := by
  have zero : BOData Q e o (fun _ y => SameRow Q y o) :=
    ⟨fun _ _ _ => ⟨o,am_refl⟩,fun _ _ _ _ yo => .inl (rc_null yo),
      fun _ _ _ _ _ _ _ xo yo => am_trans xo (am_rev yo)⟩
  have blank : BOScan Q e o (fun _ y => SameRow Q y o) o n o := by
    refine left (fun i _ => BOScan Q e o (fun _ y => SameRow Q y o) o i o)
      (fun _ _ io _ => bo_start io am_refl) ?_
    exact fun _ _ _ _ hi old ij _ => bo_next hi old ij
      (.inl ⟨cd_zero w (rc_succ hi ij) am_refl,o,am_refl,(rc_add_zero w am_refl).mpr am_refl⟩)
  refine bpf_collect w zero out hr ?_ left blank last rn ((rc_add_zero w am_refl).mpr am_refl) pz
  intro a b c d i j ha na an' ab co ad bc rd
  obtain ⟨k,hk,bk⟩ := test a b d j ha na an' ab ad rd
  exact ⟨k,hk,(ag_rows w ((rc_add_zero w co).mp bc) am_refl am_refl).mp bk⟩

#print axioms bpf_collect
#print axioms bpf_allow
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

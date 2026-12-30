import BSlActive
import BSlNonzero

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

/-- The first nonblank entry on this prime direction. In the square
    branch the missing prime term and the sign are both recorded. -/
def BSlFirst (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (p b y : X) : Prop :=
  G b y ∧ ¬ SameRow Q y o ∧
    (SameRow Q b p ∨ (am_mul Q e o p p b ∧ Smaller Q e o y o ∧
      ∃ x, G p x ∧ SameRow Q x o))

theorem bsl_live (w : rw_marked Q e o f M D P)
    (neg : Smaller Q e o y o) : ¬ SameRow Q y o :=
  fun eq => read_no_back w neg ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩

/-- A single finite exception suffices, independently of the entries
    that will be extended, of further cuts and of all later passes. -/
theorem bsl_first (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BVOutside Q e o (fun p => ∃ b y, BSlFirst Q e o G p b y) := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨hi,data⟩ := bo_layer w (bu_data w (bu_law w hA hB hh)) path
  obtain ⟨v,hv,ii⟩ := cd_mul w hi hi
  obtain ⟨m,hm,nm,all⟩ := count_common_multiple w hv
  refine bv_map (bv_join w (bv_keep hh nh) (bv_keep hm nm)) ?_
  rintro p hp ⟨keep,miss⟩
  have large := (bds_bound w (.inl hp.1) hv).resolve_right
    (fun small => miss (all p hp.1 hp.2.1 small))
  obtain ⟨x,px⟩ := data.1 p hp.1 hp.2.1
  rcases hs_row_cases w x o with xo|nx
  · obtain ⟨b,hb,pp⟩ := cd_mul w hp.1 hp.1
    obtain ⟨y,by'⟩ := data.1 b hb (aq_live w pp hp.2.1 hp.2.1)
    have neg := (bsl_nonzero w hA hB hh path hp keep pp ii large x y px by').resolve_left
      (fun no => no xo)
    exact ⟨b,y,by',bsl_live w neg,.inr ⟨pp,neg,x,px,xo⟩⟩
  exact ⟨p,x,px,nx,.inl am_refl⟩

theorem bsl_prime (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (first : BSlFirst Q e o G p b y) :
    rc_count Q e o b ∧ ¬ SameRow Q b o ∧ CountDvd Q e o p b ∧
      ∀ t, ¬ CountDvd Q e o p t → BSpAvoid Q e o t b := by
  have atom : ∀ t, ¬ CountDvd Q e o p t → BSpAvoid Q e o t p :=
    fun _ miss q hq qp qt => miss (cd_move w qt (bhc_prime w hq hp qp) am_refl)
  rcases first.2.2 with eq|⟨pp,_⟩
  · exact ⟨count_move w hp.1 (am_rev eq),fun bo => hp.2.1 (am_trans (am_rev eq) bo),
      cd_move w (cd_self w hp.1) am_refl (am_rev eq),
      fun t miss => (bsp_avoid_move w eq).mpr (atom t miss)⟩
  exact ⟨count_mul w hp.1 hp.1 pp,aq_live w pp hp.2.1 hp.2.1,⟨p,hp.1,pp⟩,
    fun t miss => (bsp_avoid_mul w hp hp.1 pp miss).mpr (atom t miss)⟩

#print axioms BSlFirst
#print axioms bsl_live
#print axioms bsl_first
#print axioms bsl_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

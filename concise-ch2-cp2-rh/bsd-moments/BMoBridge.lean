import BMoRead
import BMoMeet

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

/-- Keep the threshold fixed through every depth of a given
    equation. At the first step the aligned difference vanishes
    identically, so the full signed test is retained there. -/
def BMoTest (Q : X → X → Prop) (e o n d t A B h : X) : Prop :=
  BOThin Q e o (BUCoeff Q e o A B h) ∧
  ∀ i H, BORepeat Q e o (BUCoeff Q e o A B h) i H →
    ((∃ C x, BUChain Q e o A B i C ∧ BULive Q e o A B x ∧
      BMoMeet Q e o A B n t C (BUSpan Q e o A B C x)) ↔
      (SameRow Q i o → BOThin Q e o (BODiv Q e o H)) ∧
      (¬ SameRow Q i o → BOThin Q e o (BMoGap Q e o n d t (BODiv Q e o H))))

theorem bmo_test (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (pow : rpow_at Q e o n s d) (nt : am_mul Q e o n d t) (reach : BInReach Q e o A B n t) :
    BUClaim Q e o A B h ↔ BMoTest Q e o n d t A B h := by
  have law := bu_reading w hA hB mask
  have step : ∀ i H, BORepeat Q e o (BUCoeff Q e o A B h) i H →
      (BUAdvance Q e o A B i ↔ ∃ C x, BUChain Q e o A B i C ∧ BULive Q e o A B x ∧
        BMoMeet Q e o A B n t C (BUSpan Q e o A B C x)) ∧
      (¬ SameRow Q i o → (BOThin Q e o (BMoGap Q e o n d t (BODiv Q e o H)) ↔
        BOThin Q e o (BODiv Q e o H))) := by
    intro i H path
    have hi := (bo_layer w law.1 path).1
    obtain ⟨l,il⟩ := (an_group w).reversible.toProbeSum.total i e
    refine ⟨(bu_advance w hi il).symm.trans (bmo_rank w reach hi il),?_⟩
    intro ni
    obtain ⟨dst,_,_,_,_,_,_,_,_,_,_,transfer⟩ := bmo_read w two prime hA hB mask pow nt path il
    have left := bo_replace w dst dst (fun m _ _ hm nm => dst.2.2 m m _ _ hm nm am_refl)
      (bo_begin (n:=o) am_refl) am_refl
    have right := bo_replace w law.1 law.1
      (fun m _ _ hm nm => law.1.2.2 m m _ _ hm nm am_refl) (bo_more path il) am_refl
    exact left.symm.trans ((transfer ni o l (rc_null am_refl)
      ((rc_add_zero w am_refl).mpr am_refl)).trans right)
  apply (bu_step w law).trans
  constructor
  · rintro ⟨start,more⟩
    refine ⟨start,?_⟩
    intro i H path
    obtain ⟨rank,gap⟩ := step i H path
    have cmp := rank.symm.trans (more i H path).symm
    refine ⟨fun yes => ⟨fun _ => cmp.mp yes,fun ni => (gap ni).mpr (cmp.mp yes)⟩,?_⟩
    rintro ⟨zero,live⟩
    apply cmp.mpr
    rcases hs_row_cases w i o with io|ni
    · exact zero io
    exact (gap ni).mp (live ni)
  rintro ⟨start,more⟩
  refine ⟨start,?_⟩
  intro i H path
  obtain ⟨rank,gap⟩ := step i H path
  have cmp := rank.trans (more i H path)
  refine ⟨fun thin => cmp.mpr ⟨fun _ => thin,fun ni => (gap ni).mpr thin⟩,?_⟩
  intro yes
  rcases hs_row_cases w i o with io|ni
  · exact (cmp.mp yes).1 io
  exact (gap ni).mp ((cmp.mp yes).2 ni)

theorem bmo_reach (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (pow : rpow_at Q e o n s d) (nt : am_mul Q e o n d t) :
    BInReach Q e o A B n t := by
  obtain ⟨k,nk,_,_,reach⟩ := bin_reach w two prime hA hB mask nh pow
  have kt := am_congr w nk nt am_refl am_refl
  refine ⟨?_,?_⟩
  · rintro z ⟨pt,u,b,a,tz,rest⟩
    exact reach.1 z ⟨pt,u,b,a,am_move w tz (am_rev kt) am_refl am_refl,rest⟩
  intro C x old pt free
  obtain ⟨z,⟨live,u,b,a,kz,rest⟩,xz,fz⟩ := reach.2 C x old pt free
  exact ⟨z,⟨live,u,b,a,am_move w kz kt am_refl am_refl,rest⟩,xz,fz⟩

/-- One fixed adjacent pair suffices for all equations and depths.
    This equivalence leaves the comparison in BMoTest to prove. -/
theorem bmo_bridge (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (pow : rpow_at Q e o n s d) (nt : am_mul Q e o n d t) :
    BUBSD Q e o ↔ ∀ A B, Whole Q e o A → Whole Q e o B →
      ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o → BMoTest Q e o n d t A B h := by
  have all : ∀ A B, Whole Q e o A → Whole Q e o B →
      ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
        (BUClaim Q e o A B h ↔ BMoTest Q e o n d t A B h) :=
    fun _ _ hA hB _ mask nh => bmo_test w two prime hA hB mask pow nt
      (bmo_reach w two prime hA hB mask nh pow nt)
  exact ⟨fun claim A B hA hB h mask nh => (all A B hA hB h mask nh).mp (claim A B hA hB h mask nh),
    fun test A B hA hB h mask nh => (all A B hA hB h mask nh).mpr (test A B hA hB h mask nh)⟩

#print axioms BMoTest
#print axioms bmo_test
#print axioms bmo_reach
#print axioms bmo_bridge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

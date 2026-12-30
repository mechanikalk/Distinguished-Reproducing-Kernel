import BCnLayer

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

/-- Selection only keeps or clears an entry. A linear bound has
    the same constant for every selection. -/
theorem bcn_cut (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k)
    (linear : BGrLinear Q e o k G) : BGrLinear Q e o k (BSlSlice Q e o d t G) := by
  intro n x y hn nn hit kn
  have hy := count_mul w hk hn kn
  have blank : SameRow Q x o → Box Q e o x y := fun xo =>
    ⟨o,rc_null am_refl,⟨y,hy,((an_group w).reversible.toProbeSum.zero (ra_origin w) y).1⟩,
      .inl xo⟩
  rcases hit with ⟨m,_,dm,part⟩|⟨_,xo⟩
  · rcases part with ⟨_,xo⟩|⟨_,r,dr,rx⟩
    · exact blank xo
    have nr := am_congr w dm dr am_refl am_refl
    exact linear r x y (count_move w hn nr) (fun ro => nn (am_trans nr ro))
      rx (am_move w kn am_refl nr am_refl)
  exact blank xo

/-- Choose the exponents of the summands and the base of the endpoints
    independently. Each test still reads the original depth. -/
def BCnSample (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) (i : X) : Prop :=
  ∀ d t a p, rc_count Q e o d → ¬ SameRow Q d o → rc_count Q e o t →
    ¬ SameRow Q t o → CountDvd Q e o d t → G d a → ¬ SameRow Q a o →
    rc_count Q e o p → ¬ SameRow Q p o → ¬ SameRow Q p e →
    (BOFades Q e o F i ↔ BGrMesh Q e o p (BSlSlice Q e o d t G))

theorem bcn_sample (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (choice : BUIndependent Q e o A B i ∨ ∃ l, BUAdvance Q e o A B l) :
    BCnSample Q e o (BUCoeff Q e o A B h) G i := by
  have cost : ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ BGrLinear Q e o k G := by
    rcases choice with free|⟨_,more⟩
    · exact bgr_linear w hA hB mask nh path free
    exact (bgr_marked w hA hB mask nh more path).1
  obtain ⟨k,hk,nk,linear⟩ := cost
  intro d t a p hd nd ht nt dt da na hp np ne
  obtain ⟨dst,_,transfer,_⟩ := (bsl_active w hA hB mask path hd nd da na).2.2.2.2 t ht nt dt
  have same := (transfer o i (rc_null am_refl) ((rc_add_zero w am_refl).mpr am_refl)).symm.trans
    (bo_replace w dst dst (fun n _ _ hn nn => dst.2.2 n n _ _ hn nn am_refl)
      (bo_begin am_refl) am_refl)
  exact ⟨fun fade => bgr_restrict (same.mp fade),fun mesh =>
    same.mpr (bgr_recover w dst hk nk (bcn_cut w hk linear) hp np ne mesh)⟩

#print axioms bcn_cut
#print axioms BCnSample
#print axioms bcn_sample
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

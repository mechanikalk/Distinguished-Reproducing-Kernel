import BPyStep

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

/-- Every representation of a positive power of two supplies the
    threshold. No hypothesis on a chosen direction occurs here. -/
theorem bpy_reach (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (two : IntrinsicSum Q e e n) (pow : rpow_at Q e o n k a) (nt : am_mul Q e o n a t) :
    BInReach Q e o A B n t := by
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have prime : CountPrime Q e o n :=
    ⟨rc_succ (count_one w) two,ri_two_live w two,fun ne => am_one_live w (rc_injective w two zero ne),
      fun _ _ hx hy => factor_two w hx hy two⟩
  obtain ⟨l,nl,_,_,reach⟩ := bin_reach w two prime hA hB mask nh pow
  have lt' := am_congr w nl nt am_refl am_refl
  have move : ∀ {s u x}, SameRow Q s u → BPoFamily Q e o A B n s x → BPoFamily Q e o A B n u x := by
    rintro s u x su ⟨live,y,b,c,sy,hb,bc,hc,odd⟩
    exact ⟨live,y,b,c,am_move w sy su am_refl am_refl,hb,bc,hc,odd⟩
  refine ⟨fun _ hit => reach.1 _ (move (am_rev lt') hit),?_⟩
  intro C x closed live free
  obtain ⟨z,pole,span,fresh⟩ := reach.2 C x closed live free
  exact ⟨z,move lt' pole,span,fresh⟩

/-- At each insertion bind the old span, its marked cells and the actual
    signed reading together. Use the next reading to test all challengers
    at every positive power of two. Keep p fixed through the entire chain. -/
def BPySteps (Q : X → X → Prop) (e o A B h p i : X) (C : X → Prop) (F G : X → X → Prop) : Prop :=
  ∀ R : X → (X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop,
    (∀ j, SameRow Q j o → R j (fun _ => False) (fun _ _ => False) (BUCoeff Q e o A B h)) →
    (∀ j k I U H x y, R j I U H → IntrinsicSum Q j e k → BUPoint Q e o A B x y →
      (∀ t, BVCell Q e o p x y t → ¬ BVMarked Q e o p U t) →
      BPyStep Q e o A B p U H x y →
      (∀ n a b t, IntrinsicSum Q e e n → rpow_at Q e o n a b → am_mul Q e o n b t →
        BSgMeet Q e o A B n t I (BODiv Q e o H) x y) →
      R k (BUSpan Q e o A B I x) (BVInsert Q U x y) (BODiv Q e o H)) → R i C F G

theorem bpy_steps (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (pick : BVPick Q e o A B i C F) :
    ∃ G, BORepeat Q e o (BUCoeff Q e o A B h) i G ∧
      BVOutside Q e o (fun p => BPySteps Q e o A B h p i C F G) := by
  refine (pick (fun j I U => BVPick Q e o A B j I U ∧
    ∃ H, BORepeat Q e o (BUCoeff Q e o A B h) j H ∧
      BVOutside Q e o (fun p => BPySteps Q e o A B h p j I U H)) ?_ ?_).2
  · exact fun j jo => ⟨fun _ start _ => start j jo,_,bo_begin jo,
      bv_all w (fun _ _ _ start _ => start j jo)⟩
  rintro j k I U x y ⟨old,H,path,prev⟩ jk pt free
  obtain ⟨chain,marks,sub⟩ := bv_forget w old
  have fresh : BVFresh Q U x := fun a b hit xa =>
    free.1 ((bu_closed w chain).2.2.1 a x (sub a b hit) (am_rev xa))
  have nk := roc_live w (bo_layer w (bu_reading w hA hB mask).1 path).1 jk
  refine ⟨fun R start step => step j k I U x y (old R start step) jk pt free,
    _,bo_more path jk,bv_map (bv_join w prev (bv_join w (bv_avoid w marks pt.1 fresh)
      (bpy_step w hA hB mask nh marks path pt fresh))) ?_⟩
  rintro p _ ⟨prior,avoid,read⟩ R start step
  exact step j k I U H x y (prior R start step) jk pt (avoid y) read (fun _ _ _ _ two pow mul =>
    (bsg_meet w hA hB mask nh (bo_more path jk) nk
      (bpy_reach w hA hB mask nh two pow mul) chain pt).mp free)

/-- A single run recovers both the selection and the reading, including
    the case of no insertions. Supply a threshold from the mask itself. -/
theorem bpy_chain (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (steps : BPySteps Q e o A B h p i C F G) :
    BVPick Q e o A B i C F ∧ BORepeat Q e o (BUCoeff Q e o A B h) i G := by
  obtain ⟨_,⟨r,two,hr,_⟩,_⟩ := (bu_mask w hA hB).2 h mask
  obtain ⟨t,rt,_,_,reach⟩ := bin_reach w two hr hA hB mask nh (rpow_zero (cd_axis w hr.1))
  refine steps (fun j I U H =>
    BVPick Q e o A B j I U ∧ BORepeat Q e o (BUCoeff Q e o A B h) j H) ?_ ?_
  · exact fun j jo => ⟨fun _ start _ => start j jo,bo_begin jo⟩
  rintro j k I U H x y ⟨pick,path⟩ jk pt _ _ test
  have nk := roc_live w (bo_layer w (bu_reading w hA hB mask).1 path).1 jk
  have free := (bsg_meet w hA hB mask nh (bo_more path jk) nk reach (bv_forget w pick).1 pt).mpr
    (test r o e t two (rpow_zero (cd_axis w hr.1)) rt)
  exact ⟨fun R start step => step j k I U x y (pick R start step) jk pt free,bo_more path jk⟩

#print axioms bpy_reach
#print axioms BPySteps
#print axioms bpy_steps
#print axioms bpy_chain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

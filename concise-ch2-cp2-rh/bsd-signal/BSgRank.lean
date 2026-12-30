import BSgMeet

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

/-- Start empty and keep the actual signs of the successive points.
    Each step is tested on G, as is the final set. No step count occurs
    in the construction. -/
def BSgBuild (Q : X → X → Prop) (e o A B n t : X) (G : X → X → Prop)
    (C : X → Prop) (F : X → X → Prop) : Prop :=
  ∀ R : (X → Prop) → (X → X → Prop) → Prop,
    R (fun _ => False) (fun _ _ => False) →
    (∀ I H x y, R I H → BUPoint Q e o A B x y → BSgMeet Q e o A B n t I G x y →
      R (BUSpan Q e o A B I x) (BVInsert Q H x y)) → R C F

def BSgRealize (Q : X → X → Prop) (e o A B n t : X) (G : X → X → Prop) : Prop :=
  ∃ C F, BSgBuild Q e o A B n t G C F ∧ BSgFit Q e o A B F G

/-- The same layer recognizes each actual selection, even when the
    length of that selection differs from the layer. -/
theorem bsg_build (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) j G)
    (nj : ¬ SameRow Q j o) (reach : BInReach Q e o A B n t) :
    BSgBuild Q e o A B n t G C F ↔ ∃ i, BVPick Q e o A B i C F := by
  constructor
  · intro build
    refine build (fun I H => ∃ i, BVPick Q e o A B i I H)
      ⟨o,fun _ start _ => start o am_refl⟩ ?_
    rintro I H x y ⟨i,pick⟩ pt test
    obtain ⟨k,ik⟩ := (an_group w).reversible.toProbeSum.total i e
    have free := (bsg_meet w hA hB mask nh path nj reach (bv_forget w pick).1 pt).mpr test
    exact ⟨k,fun R start step => step i k I H x y (pick R start step) ik pt free⟩
  rintro ⟨i,pick⟩
  refine (pick (fun k I H => BVPick Q e o A B k I H ∧ BSgBuild Q e o A B n t G I H) ?_ ?_).2
  · exact fun k ko => ⟨fun _ start _ => start k ko,fun _ first _ => first⟩
  rintro a b I H x y ⟨prev,build⟩ ab pt free
  have test := (bsg_meet w hA hB mask nh path nj reach (bv_forget w prev).1 pt).mp free
  exact ⟨fun R start step => step a b I H x y (prev R start step) ab pt free,
    fun R first more => more I H x y (build R first more) pt test⟩

theorem bsg_rank (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) j G)
    (reach : BInReach Q e o A B n t) :
    BUIndependent Q e o A B j ↔ BSgRealize Q e o A B n t G := by
  rcases hs_row_cases w j o with jo|nj
  · exact ⟨fun _ => ⟨_,_,fun _ first _ => first,
      (bsg_fit w hA hB mask nh (bcu_empty jo) path).mpr am_refl⟩,fun _ => ⟨_,bu_begin jo⟩⟩
  constructor
  · rintro ⟨C,chain⟩
    obtain ⟨F,pick⟩ := bv_pick chain
    exact ⟨C,F,(bsg_build w hA hB mask nh path nj reach).mpr ⟨j,pick⟩,
      (bsg_fit w hA hB mask nh (bsg_marks w pick) path).mpr am_refl⟩
  rintro ⟨C,F,build,fit⟩
  obtain ⟨i,pick⟩ := (bsg_build w hA hB mask nh path nj reach).mp build
  have ij := (bsg_fit w hA hB mask nh (bsg_marks w pick) path).mp fit
  exact ⟨C,bu_index w (bv_forget w pick).1 ij⟩

#print axioms BSgBuild
#print axioms BSgRealize
#print axioms bsg_build
#print axioms bsg_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

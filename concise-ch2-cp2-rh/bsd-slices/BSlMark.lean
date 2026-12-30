import BSlFork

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

/-- Count the unmarked affine cells on the original prime grid.
    Exactly p such cells forces the square branch and its negative sign. -/
def BSlMark (Q : X → X → Prop) (e o A B h i : X) (H G : X → X → Prop) (p : X) : Prop :=
  ¬ CountDvd Q e o p h ∧
  ∃ m c r x b y, am_mul Q e o p p m ∧ CountRead Q e o (BVLeft Q e o A B p H) m c r ∧
    G p x ∧ IntrinsicSum Q c x p ∧ BSlFork Q e o (BUCoeff Q e o A B h) G i p b y ∧
      ((¬ SameRow Q c p ∧ SameRow Q b p ∧ SameRow Q y x) ∨
        (SameRow Q c p ∧ SameRow Q b m ∧ Smaller Q e o y o))

theorem bsl_mark (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hp : CountPrime Q e o p)
    (col : BSpColumn Q e o A B h i H G p)
    (fork : BSlFork Q e o (BUCoeff Q e o A B h) G i p b y) :
    BSlMark Q e o A B h i H G p := by
  obtain ⟨keep,m,c,r,x,_,_,_,pp,read,px,cx,_⟩ := col
  refine ⟨keep,m,c,r,x,b,y,pp,read,px,cx,fork,?_⟩
  obtain ⟨by',ny,eq|⟨sq,neg,v,pv,vo⟩⟩ := fork.1
  · have xy := data.2.2 p b x y hp.1 hp.2.1 (am_rev eq) px by'
    refine .inl ⟨?_,eq,am_rev xy⟩
    intro cp
    have co := (rc_add_zero w (show SameRow Q o o from am_refl)).mpr cp
    exact ny (am_trans (am_rev xy) ((an_group w).cancel cx co am_refl))
  have xo := am_trans (data.2.2 p p x v hp.1 hp.2.1 am_refl px pv) vo
  exact .inr ⟨(rc_add_zero w xo).mp cx,am_congr w sq pp am_refl am_refl,neg⟩

/-- The branch is determined by the surviving cell count even for a
    list of distinct abscissas with no freedom certificate. -/
theorem bsl_marks (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (list : BVList Q e o A B i H) : BVOutside Q e o (BSlMark Q e o A B h i H G) := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have col := bsp_marked w hA hB mask nh path list
  refine bv_map (bv_join w col (bsl_fresh w hA hB mask nh path)) ?_
  rintro p hp ⟨column,b,y,fork⟩
  exact bsl_mark w data hp column fork

/-- One omission count for the two grids, the rational corners,
    and every subsequent choice of a prime-power block. -/
def BSlJoint (Q : X → X → Prop) (e o A B h i : X)
    (C : X → Prop) (H G : X → X → Prop) : Prop :=
  ∀ q, IntrinsicSum Q e e q →
    ∃ I l n, BCuCorners Q e o A B i C H I ∧ BCuList Q e o A B l I ∧
      IntrinsicSum Q l e n ∧ rpow_at Q e o q i n ∧
      (∀ a b, H a b → I a b) ∧
      (∀ a b, I a b → BUPoint Q e o A B a b ∧ C a ∧ BCuMember Q e o A B i C a b) ∧
      BVOutside Q e o (fun p => BCuGrid Q e o A B h n I p ∧ BSlMark Q e o A B h i H G p)

theorem bsl_joint (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (pick : BVPick Q e o A B i C H) : BSlJoint Q e o A B h i C H G := by
  intro q two
  obtain ⟨I,l,n,corners,list,le,pow,sub,inside,_,g,_,_,_,hg,ng,grid,_⟩ :=
    bcu_joint w hA hB mask nh pick q two
  have marks := bsl_marks w hA hB mask nh path (bv_forget w pick).2.1
  have grids : BVOutside Q e o (BCuGrid Q e o A B h n I) := ⟨g,hg,ng,grid⟩
  exact ⟨I,l,n,corners,list,le,pow,sub,inside,bv_join w grids marks⟩

#print axioms BSlMark
#print axioms bsl_mark
#print axioms bsl_marks
#print axioms BSlJoint
#print axioms bsl_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

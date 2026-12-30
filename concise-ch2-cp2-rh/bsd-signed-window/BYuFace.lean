import BYuJoint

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

/-- Keep both actual cubes fixed. Any further cofinite restriction V
    can be imposed together with the whole new face. Each candidate
    reading of the successor has exactly the same signed totals. -/
def BYuInsert (Q : X → X → Prop) (e o A B h q i j : X) (C : X → Prop)
    (F : X → X → Prop) (x y : X) : Prop :=
  ∃ R S l k, BCuCorners Q e o A B i C F R ∧
    BCuCorners Q e o A B j (BUSpan Q e o A B C x) (BVInsert Q F x y) S ∧
    rpow_at Q e o q i l ∧ rpow_at Q e o q j k ∧
    ∀ G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      BORepeat Q e o (BUCoeff Q e o A B h) j (BODiv Q e o G) ∧
      (∀ s H, BORepeat Q e o (BUCoeff Q e o A B h) s H →
        (BOAgree Q e o (BOTotal Q e o (BODiv Q e o G)) (BOTotal Q e o H) ↔ SameRow Q j s)) ∧
      ∀ V', BVOutside Q e o V' → BYuRun Q e o A B h j
        (fun p => BQtFace Q e o A B h j l k x C F G R S p ∧ V' p)

def BYuFace (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ q i j, IntrinsicSum Q e e q → rc_count Q e o i → IntrinsicSum Q i e j →
      (∀ C F x y, BVPick Q e o A B i C F → BUPoint Q e o A B x y →
        BUFree Q e o A B C x → BYuInsert Q e o A B h q i j C F x y) ∧
      (BUIndependent Q e o A B j →
        ∃ C F x y, BVPick Q e o A B i C F ∧ BUPoint Q e o A B x y ∧
          BUFree Q e o A B C x ∧ BYuInsert Q e o A B h q i j C F x y)

theorem byu_face (w : rw_marked Q e o f M D P) (both : BYuJoint Q e o) :
    BYuFace Q e o := by
  intro A B h hA hB mask nh q i j two hi ij
  have any : ∀ C F x y, BVPick Q e o A B i C F → BUPoint Q e o A B x y →
      BUFree Q e o A B C x → BYuInsert Q e o A B h q i j C F x y := by
    intro C F x y pick pt free
    obtain ⟨R,S,l,k,_,_,_,_,old,new,left,right,all⟩ :=
      bqt_pair w hA hB mask nh two ij pick pt free
    refine ⟨R,S,l,k,old,new,left,right,?_⟩
    intro G path
    obtain ⟨step,outside,_⟩ := all G path
    refine ⟨step,((bu_reading w hA hB mask).2.2.2 j _ step).2.2.2,?_⟩
    intro V' extra
    exact both A B h hA hB mask nh j (rc_succ hi ij) _ (bv_join w outside extra)
  refine ⟨any,?_⟩
  intro independent
  obtain ⟨C,x,chain,live,interval⟩ := (bu_advance w hi ij).mp independent
  have free := (bu_interval w (bu_closed w chain).2 live).mpr interval
  obtain ⟨F,pick⟩ := bv_pick chain
  obtain ⟨y,pt⟩ := live
  exact ⟨C,F,x,y,pick,pt,free,any C F x y pick pt free⟩

#print axioms BYuInsert
#print axioms BYuFace
#print axioms byu_face
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

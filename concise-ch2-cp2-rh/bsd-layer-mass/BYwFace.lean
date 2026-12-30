import BYwCore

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

/-- Both cubes and the preceding row are fixed first. At the one prime
    used for the whole face, a negative power occurs at every
    depth. Every finite exclusion missing that prime retains quadratic
    loss at all sufficiently late endpoints of its own row. -/
def BYwFace (Q : X → X → Prop) (e o A B h q i j : X) (G : X → X → Prop) : Prop :=
  ∃ C F R S x y l k, BCuCorners Q e o A B i C F R ∧
    BCuCorners Q e o A B j (BUSpan Q e o A B C x) (BVInsert Q F x y) S ∧
    rpow_at Q e o q i l ∧ rpow_at Q e o q j k ∧
    ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
      ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ ¬ CountDvd Q e o p t ∧
        BQtFace Q e o A B h j l k x C F G R S p ∧ BXqGrid Q e o A B h p ∧
        ∀ a H, BORepeat Q e o (BUCoeff Q e o A B h) a H →
          BYwRed Q e o q p H ∧ BSpRed Q e o H p ∧ ∀ u, rc_count Q e o u → ¬ SameRow Q u o →
            ¬ CountDvd Q e o p u → BYqBoth Q e o (BSpRough Q e o u H)

theorem byw_face (w : rw_marked Q e o f M D P) (core : BYwCore Q e o)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e q)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (ind : BUIndependent Q e o A B j) (loss : BYwAll Q e o G) :
    BYwFace Q e o A B h q i j G := by
  have hi := (bo_layer w (bu_reading w hA hB mask).1 path).1
  obtain ⟨C,x,chain,live,interval⟩ := (bu_advance w hi ij).mp ind
  have free := (bu_interval w (bu_closed w chain).2 live).mpr interval
  obtain ⟨F,pick⟩ := bv_pick chain
  obtain ⟨y,pt⟩ := live
  obtain ⟨R,S,l,k,_,_,_,_,old,new,left,right,all⟩ :=
    bqt_pair w hA hB mask nh two ij pick pt free
  have supply := (core A B h hA hB mask nh i G path).2.2.2.1.mp loss
  refine ⟨C,F,R,S,x,y,l,k,old,new,left,right,?_⟩
  intro t ht nt
  obtain ⟨r,hr,nr,keep⟩ := bv_join w (all G path).2.1 (bv_keep ht nt)
  obtain ⟨p,hp,pr,red⟩ := supply r hr nr
  obtain ⟨face,pt'⟩ := keep p hp pr
  have ph := byw_keep w hA hB mask hp red
  refine ⟨p,hp,ph,pt',face,bxq_grid w hA hB mask hp ph,?_⟩
  intro a H other
  obtain ⟨link,big⟩ := (core A B h hA hB mask nh a H other).2.2.2.2.2.2
    p q hp two
  have hit := link.mp red
  exact ⟨big.mp hit,hit,fun u hu nu pu => ((core A B h hA hB mask nh a H other).2.1 u hu nu).2.mpr
    ⟨p,hp,pu,hit⟩⟩

/-- Extract the point and the size comparison separately. This
    direction uses no estimate on the signed total. -/
theorem byw_extract (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e q)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (joint : BYwFace Q e o A B h q i j G) :
    BUIndependent Q e o A B j ∧ BYwAll Q e o G := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,pow,_,all⟩ := joint
  obtain ⟨_,_,_,_,face,_⟩ := all e (count_one w) (am_one_live w)
  refine ⟨byu_extract w two pow face,?_⟩
  intro t ht nt
  obtain ⟨_,_,_,pt,_,_,each⟩ := all t ht nt
  exact (each i G path).2.2 t ht nt pt

#print axioms BYwFace
#print axioms byw_face
#print axioms byw_extract
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

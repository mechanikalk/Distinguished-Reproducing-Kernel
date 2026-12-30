import BYvGrid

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

/-- Fix the earlier reading G and both faces before asking for a
    precision, an exclusion or a sign depth. Use the prime from the
    face test for every product and every offset in the block. -/
def BYvFace (Q : X → X → Prop) (e o A B h q i j : X) (G : X → X → Prop) : Prop :=
  ∃ C F R S x l k, rpow_at Q e o q i l ∧ rpow_at Q e o q j k ∧
    ∀ m E t, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o E →
      rc_count Q e o t → ¬ SameRow Q t o →
      ∃ p r N, BYuHit Q e o A B h E r N
        (fun p => BQtFace Q e o A B h j l k x C F G R S p ∧
          ¬ CountDvd Q e o p t ∧ BYvGrid Q e o G m p) p

/-- A direction yields this joint comparison when the successor fades.
    Extracting the direction from the full face requires no fading. -/
theorem byv_extract (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e q)
    (meet : BYvFace Q e o A B h q i j G) : BUIndependent Q e o A B j := by
  obtain ⟨_,_,_,_,_,_,_,pow,_,all⟩ := meet
  obtain ⟨_,_,_,_,⟨face,_⟩,_⟩ := all e o e (count_one w) (am_one_live w)
    (rc_null am_refl) (count_one w) (am_one_live w)
  exact byu_extract w two pow face

theorem byv_face (w : rw_marked Q e o f M D P) (core : BYvCore Q e o)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e q)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (fade : BOFades Q e o (BUCoeff Q e o A B h) j)
    (ind : BUIndependent Q e o A B j) : BYvFace Q e o A B h q i j G := by
  have hi := (bo_layer w (bu_reading w hA hB mask).1 path).1
  obtain ⟨C,x,chain,live,interval⟩ := (bu_advance w hi ij).mp ind
  have free := (bu_interval w (bu_closed w chain).2 live).mpr interval
  obtain ⟨F,pick⟩ := bv_pick chain
  obtain ⟨y,pt⟩ := live
  obtain ⟨R,S,l,k,_,_,_,_,_,_,left,right,all⟩ :=
    bqt_pair w hA hB mask nh two ij pick pt free
  have runs := core A B h hA hB mask nh i j G path ij fade
  obtain ⟨H,next,thin⟩ := fade
  have supply := byu_supply w (byu_core w) hA hB mask nh next (count_one w)
    ((be_after w).mp thin e (count_one w) (am_one_live w))
  refine ⟨C,F,R,S,x,l,k,left,right,?_⟩
  intro m E t hm nm hE ht nt
  have aligned := bv_join w (bv_keep ht nt) (byv_grid w runs hm nm)
  have extra := bv_join w (all G path).2.1 aligned
  obtain ⟨r,hr,nr,keep⟩ := bv_join w extra (bxq_link w hA hB mask nh hE)
  obtain ⟨p,hp,pr,b,d,z,pd,nb,dz,neg⟩ := supply r hr nr
  exact ⟨p,r,d,byu_hit w hA hB mask nh keep
    ⟨hp,(keep p hp pr).2.1,pr,b,d,z,pd,nb,bo_inside w,dz,neg⟩⟩

def BYvJoint (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ q i j G, IntrinsicSum Q e e q → BORepeat Q e o (BUCoeff Q e o A B h) i G →
      IntrinsicSum Q i e j → BOFades Q e o (BUCoeff Q e o A B h) j →
        (BUIndependent Q e o A B j ↔ BYvFace Q e o A B h q i j G)

theorem byv_joint (w : rw_marked Q e o f M D P) (core : BYvCore Q e o) : BYvJoint Q e o :=
  fun _ _ _ hA hB mask nh _ _ _ _ two path ij fade =>
    ⟨byv_face w core hA hB mask nh two path ij fade,byv_extract w two⟩

#print axioms BYvFace
#print axioms byv_extract
#print axioms byv_face
#print axioms BYvJoint
#print axioms byv_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

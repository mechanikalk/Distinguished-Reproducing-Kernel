import BYuFace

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

/-- Fix the two grids before the sign depth E and before the exclusion.
    The full face clause includes the point and replacement proofs at
    every new occupied cell. No chain is requested separately. -/
def BYuMeet (Q : X → X → Prop) (e o A B h q i j : X) : Prop :=
  ∃ C F G R S x l k, BORepeat Q e o (BUCoeff Q e o A B h) i G ∧
    rpow_at Q e o q i l ∧ rpow_at Q e o q j k ∧
    ∀ E t, rc_count Q e o E → rc_count Q e o t → ¬ SameRow Q t o →
      ∃ p r N, BYuHit Q e o A B h E r N
        (fun p => BQtFace Q e o A B h j l k x C F G R S p ∧ ¬ CountDvd Q e o p t) p

/-- Extract an actual new cell before using its replacement property.
    The positive count alone gives no chain. -/
theorem byu_extract (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e q) (pow : rpow_at Q e o q i l)
    (face : BQtFace Q e o A B h j l k x C F G R S p) :
    BUIndependent Q e o A B j := by
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,side,al,_⟩,_,every⟩ := face
  have nl := bmo_live w (ri_two_live w two) pow
  obtain ⟨t,_,_,_,atT⟩ := (bt_pick w side).resolve_left (fun ao => nl (am_trans (am_rev al) ao))
  obtain ⟨a,b,ab,cell⟩ := atT.2
  have pick := (every t a b atT ab cell).2.2.2.1
  exact ⟨_,(bv_forget w pick).1⟩

/-- The additional sign restrictions have exactly the same cost
    at all successor depths. -/
theorem byu_meet (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e q)
    (hi : rc_count Q e o i) (ij : IntrinsicSum Q i e j) :
    BYuMeet Q e o A B h q i j ↔
      BUIndependent Q e o A B j ∧ BXqSupply Q e o (BUCoeff Q e o A B h) := by
  constructor
  · rintro ⟨C,F,G,R,S,x,l,k,_,pow,_,all⟩
    obtain ⟨_,_,_,_,⟨face,_⟩,_⟩ := all i e hi (count_one w) (am_one_live w)
    refine ⟨byu_extract w two pow face,?_⟩
    intro t ht nt
    obtain ⟨p,_,_,⟨hp,_,_,b,d,z,pd,nb,_,dz,neg⟩,⟨_,pt⟩,_⟩ := all i t hi ht nt
    exact ⟨p,hp,pt,b,d,z,pd,nb,dz,neg⟩
  rintro ⟨independent,supply⟩
  obtain ⟨C,x,chain,live,interval⟩ := (bu_advance w hi ij).mp independent
  have free := (bu_interval w (bu_closed w chain).2 live).mpr interval
  obtain ⟨F,pick⟩ := bv_pick chain
  obtain ⟨y,pt⟩ := live
  obtain ⟨R,S,l,k,_,_,_,_,_,_,left,right,all⟩ :=
    bqt_pair w hA hB mask nh two ij pick pt free
  obtain ⟨G,path⟩ := (bu_reading w hA hB mask).2.2.1 i hi
  refine ⟨C,F,G,R,S,x,l,k,path,left,right,?_⟩
  intro E t hE ht nt
  have extra := bv_join w (all G path).2.1 (bv_keep ht nt)
  obtain ⟨r,hr,nr,keep⟩ := bv_join w extra (bxq_link w hA hB mask nh hE)
  obtain ⟨p,hp,pr,b,d,z,pd,nb,dz,neg⟩ := supply r hr nr
  exact ⟨p,r,d,byu_hit w hA hB mask nh keep
    ⟨hp,(keep p hp pr).2.1,pr,b,d,z,pd,nb,bo_inside w,dz,neg⟩⟩

#print axioms BYuMeet
#print axioms byu_extract
#print axioms byu_meet
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

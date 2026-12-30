import BIBalance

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


variable {C : X → X → X → X → X → X → X → X → X → X → Prop}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {N : (X × (α → X)) × (X × (α → X))} {h g : X}

/-- At a split keep the original representatives and exhibit a
    second cell with that same square. Read both lines on this graph. -/
def BISplit (Q : X → X → Prop) (e o i n : X) (K L : X → X → X → Prop)
    (C : X → X → X → X → X → X → X → X → X → X → Prop) {α : Type}
    (F : (α → X → Prop) → X → Prop) (R : (α → X) → (α → X) → Prop)
    (N : (X × (α → X)) × (X × (α → X)))
    (x y a z h : X) : Prop :=
  HVAt Q C z z o e ∧ BISecond Q e o C z n ∧ ¬ SameRow Q n o ∧
    BSDRankOne Q e o F R N h ∧ BIRankTwo Q e o i z F R N ∧
    ∃ u v r s b g U V Y Z t, ap_value Q e o u v b ∧
      Aligned Q e g ∧ am_mul Q e o i g b ∧ am_mul Q e o b b z ∧
      IntrinsicSum Q a b o ∧ ¬ SameRow Q h g ∧
      SameCell K L x y u v ∧ IntrinsicSum Q x x r ∧ IntrinsicSum Q u u s ∧
      ¬ SameCell K L r y s v ∧
      HMEigen Q e o F R (HMCore Q e o F R N) h U V ∧
      HMEigen Q e o F R (HMCore Q e o F R N) g Y Z ∧ HTPair Q e o F U Y t ∧ SameRow Q t o

theorem bi_split (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (seq : HVSequence Q e o i p C) (pn : NormAt Q e o p n)
    (idx : IndexSum Q o I F) (seed : HOSpace Q e o F R N)
    (law : BILaw Q e o p C) (balance : BIBalance Q e o i K L C F R N)
    (junction : ∀ x y a z, ap_value Q e o x y a → am_mul Q e o a a z →
      BSDJunction Q e o K L i p n q x y a z)
    (xy : ap_value Q e o x y a) (aa : am_mul Q e o a a z)
    (rh : Aligned Q e h) (ih : am_mul Q e o i h a) (hit : BSDHidden Q K L x y) :
    BISplit Q e o i n K L C F R N x y a z h := by
  have rz := am_closed w aa xy.1
  have atCell := junction x y a z xy aa
  have simple := (atCell.2.2.1 C seq).mp hit
  obtain ⟨t,val,_⟩ := id simple
  have te := ((atCell.2.1 o t).mp (hv_at seq val)).2
  have root := (hv_unique (c':=o) (t':=e) w seq val).mpr ⟨am_refl,am_rev te⟩
  obtain ⟨m,_,_,pm,nm,_,_,_,_,read⟩ := (law z rz).2.2 o e root
  have nn : ¬ SameRow Q n o := fun no => nm (am_trans (norm_unique w pm pn) no)
  have lead : BISecond Q e o C z n := by
    obtain ⟨_,_,ee,bm,_,all⟩ := (read am_refl).2.2
    exact (all n).mpr (am_congr w am_one_left bm
      (am_congr w am_one_left ee am_refl am_refl) (norm_unique w pn pm))
  have nz : ¬ SameRow Q z o := by
    intro zo
    have pos : ro_real_square Q e o z :=
      ⟨o,am_star_zero,am_move w (am_zero_right w (am_null w)) am_refl am_refl (am_rev zo)⟩
    exact (bsd_positive w pos (hv_at seq root)).2 am_refl
  obtain ⟨g,b,rg,ig,bb,opp,ne,_⟩ := bi_signs w hi rh ih aa nz
  have be := ap_scalar w (am_closed w ig rg)
  have hidden := ((junction b e b z be bb).2.2.1 C seq).mpr simple
  have ranks := balance.1 h a z rh ih aa
  have rank := ranks.1.mp simple
  obtain ⟨U,V,one⟩ := (bsd_minor w idx seed).mp rank
  obtain ⟨Y,Z,two⟩ := (bsd_minor w idx seed).mp ((balance.1 g b z rg ig bb).1.mp simple)
  obtain ⟨l,pair,zero⟩ := bi_orthogonal w idx seed one two ne
  obtain ⟨r,xr⟩ := (sight_scale w).1 x
  obtain ⟨s,bs⟩ := (sight_scale w).1 b
  obtain ⟨same,_,diff⟩ := balance.2 x y b e r s a b h g U V Y Z l xy be xr bs rh ih rg ig
    one two pair hit hidden
  exact ⟨root,lead,nn,rank,ranks.2.1.mp ⟨n,lead,nn⟩,b,e,r,s,b,g,U,V,Y,Z,l,be,rg,ig,bb,
    opp,ne,same,xr,bs,diff.mpr zero,one,two,pair,zero⟩

#print axioms BISplit
#print axioms bi_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

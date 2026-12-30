import BSReading
import BISplit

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
variable {W : X}

/-- What survives on the rational points? Even an orthogonal pair of
    signed states induces a single comparison on the rational points.
    Both signs and the live minor occur in this same realization. -/
def BSVisible (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i p n q c W : X) (C : X → X → X → X → X → X → X → X → X → X → Prop)
    {α : Type}
    (F : (α → X → Prop) → X → Prop) (R : (α → X) → (α → X) → Prop)
    (N : (X × (α → X)) × (X × (α → X))) : Prop :=
  (∀ h a, Aligned Q e h → am_mul Q e o i h a → BSDRankOne Q e o F R N h →
    BSReading Q e o K L i p n q c W a) ∧
  ∃ x y h g a b s U V Y Z t, BSDHidden Q K L x y ∧ ap_value Q e o x y a ∧
    Aligned Q e h ∧ am_mul Q e o i h a ∧ am_mul Q e o a a s ∧
    Aligned Q e g ∧ am_mul Q e o i g b ∧ am_mul Q e o b b s ∧
    IntrinsicSum Q a b o ∧ ¬ SameRow Q h g ∧
    BISplit Q e o i n K L C F R N x y a s h ∧
    HMEigen Q e o F R (HMCore Q e o F R N) h U V ∧
    HMEigen Q e o F R (HMCore Q e o F R N) g Y Z ∧
    HTPair Q e o F U Y t ∧ SameRow Q t o ∧
    BSReading Q e o K L i p n q c W a ∧ BSReading Q e o K L i p n q c W b ∧
    ∀ x u y v, ZRational Q e o x → ZRational Q e o u → FibrePoint Q e o c x u →
      ZRational Q e o y → ZRational Q e o v → FibrePoint Q e o c y v →
      (BSAgree Q e o a x y ↔ BSAgree Q e o b x y)

theorem bs_visible (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n) (en : IntrinsicSum Q e n q)
    (seq : HVSequence Q e o i p C)
    (idx : IndexSum Q o I F) (seed : HOSpace Q e o F R N)
    (law : BILaw Q e o p C) (balance : BIBalance Q e o i K L C F R N)
    (junction : ∀ x y a z, ap_value Q e o x y a → am_mul Q e o a a z →
      BSDJunction Q e o K L i p n q x y a z)
    (read : ∀ a s, am_mul Q e o a a s → IntrinsicSum Q q s o →
      BSReading Q e o K L i p n q c W a)
    (hit : BSDHidden Q K L x y) : BSVisible Q e o K L i p n q c W C F R N := by
  have get : ∀ h a, Aligned Q e h → am_mul Q e o i h a → BSDRankOne Q e o F R N h →
      BSReading Q e o K L i p n q c W a := by
    intro h a rh ih rank
    have ra := am_closed w ih rh
    obtain ⟨s,aa,_⟩ := am_total w ra a
    obtain ⟨_,val,_⟩ := (balance.1 h a s rh ih aa).1.mpr rank
    exact read a s aa ((bsd_coefficient w hi hp pn en (am_closed w aa ra)).mp (hv_at seq val)).1
  obtain ⟨a,xy,_⟩ := ap_total w x y
  obtain ⟨s,aa,_⟩ := am_total w xy.1 a
  obtain ⟨h,rh,ih⟩ := (junction x y a s xy aa).2.2.2.1
  have split := bi_split w hi seq pn idx seed law balance junction xy aa rh ih hit
  obtain ⟨_,_,_,_,b,g,U,V,Y,Z,t,_,rg,ig,bb,opp,diff,_,_,_,_,one,two,pair,zero⟩ :=
    split.2.2.2.2.2
  have left := get h a rh ih ((bsd_minor w idx seed).mpr ⟨U,V,one⟩)
  have right := get g b rg ig ((bsd_minor w idx seed).mpr ⟨Y,Z,two⟩)
  refine ⟨get,x,y,h,g,a,b,s,U,V,Y,Z,t,hit,xy,rh,ih,aa,rg,ig,bb,opp,diff,
    split,one,two,pair,zero,left,right,?_⟩
  intro X' u Y' v rx ru pt ry rv other
  exact (left.2.2.2.2.2 X' u Y' v rx ru pt ry rv other).trans
    (right.2.2.2.2.2 X' u Y' v rx ru pt ry rv other).symm

#print axioms BSVisible
#print axioms bs_visible
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

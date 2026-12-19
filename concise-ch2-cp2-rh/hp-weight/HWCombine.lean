import HWCancel
import HWShare
import HWFirst

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {U V Y Z N B C : (X × (α → X)) × (X × (α → X))}

variable {φ ρ : α → X} {ν : α}
variable {E : (X × (α → X)) × (X × (α → X))}

/-- Entire columns, including transverse tests. -/
def HWCombine (Q : X → X → Prop) (e o : X) {α : Type}
    (F : (α → X → Prop) → X → Prop) (N U V Z : (X × (α → X)) × (X × (α → X))) : Prop :=
  ∀ B C E, HWPart Q e o F N U B → HWPart Q e o F N V C → HWPart Q e o F N Z E →
    ∀ Y, HTValid Q e Y → ∀ a b c, HTPair Q e o F B Y a → HTPair Q e o F C Y b →
      HTPair Q e o F E Y c → IntrinsicSum Q a b c

/-- Two equal signed readings at N fix both factors. The first-slot
    component uses their sum. -/
theorem hw_factors (w : rw_marked Q e o f M D P)
    (nx : ¬ SameRow Q x o) (rr : IntrinsicSum Q r r s) (tt : IntrinsicSum Q t t s)
    (ax : am_mul Q e o a x r) (bx : am_mul Q e o b x t) (cx : am_mul Q e o c x s) :
    SameRow Q a b ∧ IntrinsicSum Q a a c := by
  have ab := ho_cancel w nx (am_move w ax am_refl am_refl (ri_half_unique w rr tt am_refl)) bx
  obtain ⟨d,rd,aa,_⟩ := ah_sum w (ad_axis w ax) (ad_axis w ax)
  obtain ⟨y,dy,_⟩ := am_total w rd x
  have ys := (an_group w).single (ad_right w (an_group w) aa ax ax dy) rr
  have dc := ho_cancel w nx (am_move w dy am_refl am_refl ys) cx
  exact ⟨ab,(ag_rows w am_refl am_refl dc).mp aa⟩

theorem hw_combine (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (probe : HMProbe Q e o I F R ν N)
    (rx : Aligned Q e x) (atν : SameRow Q (φ ν) x) (nx : ¬ SameRow Q x o)
    (hg : IntrinsicSum Q h g o) (nh : ¬ SameRow Q h o)
    (plus : HWShare Q e o I F R N ((e,φ),(k,ρ)) ((h,φ),(e,ρ)) h s)
    (minus : HWShare Q e o I F R N ((e,φ),(l,ρ)) ((g,φ),(e,ρ)) g s)
    (base : HWFirst Q e o I F N ((e,φ),(o,ρ)) s) :
    HWCombine Q e o F N ((e,φ),(k,ρ)) ((e,φ),(l,ρ)) ((e,φ),(o,ρ)) := by
  obtain ⟨p,r,B₀,_,rr,_,_,bn,one,_⟩ := plus
  obtain ⟨m,t,C₀,_,tt,_,_,cn,two,_⟩ := minus
  obtain ⟨_,E₀,_,_,_,en,_,_,_,_,three,_⟩ := base
  have rp := ho_valid p.1.1.1
  have rm := ho_valid m.1.1.1
  have rd : HTValid Q e ((e,φ),(o,ρ)) := ⟨am_unit,am_null w⟩
  have rn := ho_valid probe.1
  have pn := hw_probe (ρ:=ρ) w idx probe rp.2 rx atν
  have mn := hw_probe (ρ:=ρ) w idx probe rm.2 rx atν
  have dn := hw_probe (ρ:=ρ) w idx probe (am_null w) rx atν
  intro B C E left right first
  have same₁ := (one _ _ p).2.1 _ left
  have same₂ := (two _ _ m).2.1 _ right
  have same₃ := three _ first
  obtain ⟨a',aN⟩ := ht_pair_total w idx left.1 rn
  obtain ⟨b',bN⟩ := ht_pair_total w idx right.1 rn
  obtain ⟨c',cN⟩ := ht_pair_total w idx first.1 rn
  obtain ⟨a,sa⟩ := left.2.1
  obtain ⟨b,sb⟩ := right.2.1
  obtain ⟨c,sc⟩ := first.2.1
  have ax := sa _ rn _ _ pn (hw_rows w aN (hk_pair_change w idx same₁ aN bn))
  have bx := sb _ rn _ _ mn (hw_rows w bN (hk_pair_change w idx same₂ bN cn))
  have cx := sc _ rn _ _ dn (hw_rows w cN (hk_pair_change w idx same₃ cN en))
  obtain ⟨ab,aa⟩ := hw_factors w nx rr tt ax bx cx
  intro Y ry u v y by' cy ey
  obtain ⟨i,py⟩ := ht_pair_total w idx rp ry
  obtain ⟨j,my⟩ := ht_pair_total w idx rm ry
  obtain ⟨q,dy⟩ := ht_pair_total w idx rd ry
  obtain ⟨z,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  have qq := hw_cancel w idx (hk_full w idx (hm_full w idx p)).1
    (hk_full w idx (hm_full w idx m)).1 hg nh ry py my dy ij
  obtain ⟨w',az,_⟩ := am_total w (ad_axis w ax) z
  obtain ⟨d,aq,_⟩ := am_total w (ad_axis w ax) q
  have wy := (an_group w).single (ag_distrib w qq aq aq az)
    (ad_right w (an_group w) aa aq aq (sc Y ry _ _ dy ey))
  exact ag_distrib w ij (sa Y ry _ _ py by')
    (am_move w (sb Y ry _ _ my cy) (am_rev ab) am_refl am_refl)
    (am_move w az am_refl am_refl wy)

#print axioms HWCombine
#print axioms hw_factors
#print axioms hw_combine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

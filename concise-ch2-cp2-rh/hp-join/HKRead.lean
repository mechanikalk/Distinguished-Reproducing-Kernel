import HOReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h k l m n p q r s t u v x y z : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {A B C : X × (α → X)}
variable {U V W Y : (X × (α → X)) × (X × (α → X))}

/-- At a tested place compare every name for each weighted entry. -/
def HKRow (Q : X → X → Prop) (e o : X) {α : Type} (A B : X × (α → X)) (j : α) : Prop :=
  ∀ x y, am_mul Q e o A.1 (A.2 j) x → am_mul Q e o B.1 (B.2 j) y → SameRow Q x y

def HKSame (Q : X → X → Prop) (e o : X) {α : Type} (I : α → Prop)
    (U V : (X × (α → X)) × (X × (α → X))) : Prop :=
  (∀ j, I j → HKRow Q e o U.1 V.1 j) ∧ (∀ j, I j → HKRow Q e o U.2 V.2 j)

/-- Two diagonal readings a,b and their two mixed readings c,d.
    The excess of the diagonal sum is a real square that vanishes
    exactly under the stated agreement of rows. -/
def HKGap (Q : X → X → Prop) (e o a b c d : X) (agree : Prop) : Prop :=
  ∃ s t g, IntrinsicSum Q a b s ∧ IntrinsicSum Q c d t ∧
    IntrinsicSum Q t g s ∧ ro_real_square Q e o g ∧ (SameRow Q g o ↔ agree)

/-- Combine two comparisons by adding corresponding entries. -/
theorem hk_gap_add (w : rw_marked Q e o f M D P) {left right both : Prop}
    (one : HKGap Q e o a b c d left) (two : HKGap Q e o k l m n right)
    (ak : IntrinsicSum Q a k p) (bl : IntrinsicSum Q b l q)
    (cm : IntrinsicSum Q c m r) (dn : IntrinsicSum Q d n s)
    (join : left ∧ right ↔ both) : HKGap Q e o p q r s both := by
  obtain ⟨i,j,g,ab,cd,jg,pg,first⟩ := one
  obtain ⟨u,v,h,kl,mn,vh,ph,second⟩ := two
  have grp := an_group w
  have add := grp.reversible.toProbeSum.total
  obtain ⟨x,iu⟩ := add i u
  obtain ⟨y,jv⟩ := add j v
  obtain ⟨z,gh⟩ := add g h
  refine ⟨x,y,z,raq_medial w ab kl ak bl iu,raq_medial w cd mn cm dn jv,
    raq_medial w jg vh jv gh iu,ro_add w pg ph gh,?_,?_⟩
  · intro blank
    have split := ro_proper w pg ph ((ag_rows w am_refl am_refl blank).mp gh)
    exact join.mp ⟨first.mp split.1,second.mp split.2⟩
  intro agree
  obtain ⟨gl,hl⟩ := join.mpr agree
  exact grp.single ((ag_rows w (first.mpr gl) (second.mpr hl) am_refl).mp gh)
    (grp.reversible.toProbeSum.zero (ra_origin w) o).1

theorem hk_weights (w : rw_marked Q e o f M D P) (read : HTRead Q e o F A B t) :
    Aligned Q e A.1 ∧ Aligned Q e B.1 := by
  obtain ⟨_,_,_,_,bc,ac,_⟩ := read
  exact ⟨ad_axis w ac,am_star_axis w bc⟩

theorem hk_empty (w : rw_marked Q e o f M D P)
    (read : HTRead Q e o (fun _ t => t = o) A B t) : SameRow Q t o := by
  obtain ⟨m,_,_,eq,_,_,km⟩ := read
  change m = o at eq
  cases eq
  exact (am_zero w km).mpr (.inr am_refl)

/-- Distribute the weight across the final insertion. Only the new
    place needs names for its two weighted points. -/
theorem hk_split (w : rw_marked Q e o f M D P) {j : α}
    (read : HTRead Q e o (SumNext Q F j) A B t) :
    ∃ a b, HTRead Q e o F A B a ∧
      (∀ x y, am_mul Q e o A.1 (A.2 j) x → am_mul Q e o B.1 (B.2 j) y →
        ap_value Q e o x y b) ∧ IntrinsicSum Q a b t := by
  obtain ⟨m,c,k,⟨u,v,prev,last,uv⟩,bc,ac,km⟩ := read
  obtain ⟨a,ku,_⟩ := am_total w (ad_axis w km) u
  obtain ⟨b,kv,_⟩ := am_total w (ad_axis w km) v
  exact ⟨a,b,⟨u,c,k,prev,bc,ac,ku⟩,fun _ _ ax by' => ho_weight w last ax by' bc ac kv,
    ag_distrib w uv ku kv km⟩

/-- The finite sum of the pointwise gaps detects every tested row,
    including when the two tables use different weights. -/
theorem hk_read_gap (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (aa : HTRead Q e o F A A a) (bb : HTRead Q e o F B B b)
    (ab : HTRead Q e o F A B c) (ba : HTRead Q e o F B A d) :
    HKGap Q e o a b c d (∀ j, I j → HKRow Q e o A B j) := by
  obtain ⟨ra,rb⟩ := hk_weights w ab
  have grp := an_group w
  refine idx (fun J G => ∀ a b c d, HTRead Q e o G A A a → HTRead Q e o G B B b →
    HTRead Q e o G A B c → HTRead Q e o G B A d →
    HKGap Q e o a b c d (∀ j, J j → HKRow Q e o A B j)) ?_ ?_ a b c d aa bb ab ba
  · intro a b c d aa bb ab ba
    have zero := (grp.reversible.toProbeSum.zero (ra_origin w) o).1
    exact ⟨o,o,o,(ag_rows w (hk_empty w aa) (hk_empty w bb) am_refl).mpr zero,
      (ag_rows w (hk_empty w ab) (hk_empty w ba) am_refl).mpr zero,
      zero,ro_zero,fun _ _ h => h.elim,fun _ => am_refl⟩
  intro J G j ih _ a b c d aa bb ab ba
  obtain ⟨_,p,prevA,lastA,pa⟩ := hk_split w aa
  obtain ⟨_,q,prevB,lastB,qb⟩ := hk_split w bb
  obtain ⟨_,r,prevAB,lastAB,rc⟩ := hk_split w ab
  obtain ⟨_,s,prevBA,lastBA,sd⟩ := hk_split w ba
  obtain ⟨x,ax,_⟩ := am_total w ra (A.2 j)
  obtain ⟨y,by',_⟩ := am_total w rb (B.2 j)
  obtain ⟨z,g,yz,zz,test⟩ := plane_distance w x y
  obtain ⟨u,pq⟩ := grp.reversible.toProbeSum.total p q
  obtain ⟨v,rs⟩ := grp.reversible.toProbeSum.total r s
  have vg := plane_gap w (lastA x x ax ax) (lastB y y by' by') yz zz
    (lastAB x y ax by') (lastBA y x by' ax) pq rs
  have step : HKGap Q e o p q r s (SameRow Q x y) := ⟨u,v,g,pq,rs,vg,ro_diag w zz,test⟩
  refine hk_gap_add w (ih _ _ _ _ prevA prevB prevAB prevBA) step pa qb rc sd ⟨?_,?_⟩
  · rintro ⟨old,xy⟩ i (hi|rfl)
    · exact old i hi
    intro x' y' ax' by''
    exact am_trans (am_congr w ax' ax am_refl am_refl)
      (am_trans xy (am_congr w by' by'' am_refl am_refl))
  intro all
  exact ⟨fun i hi => all i (.inl hi),all j (.inr rfl) x y ax by'⟩

/-- The full paired gap vanishes exactly on agreement in both slots. -/
theorem hk_pair_gap (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (vv : HTPair Q e o F V V a) (yy : HTPair Q e o F Y Y b)
    (vy : HTPair Q e o F V Y c) (yv : HTPair Q e o F Y V d) :
    HKGap Q e o a b c d (HKSame Q e o I V Y) := by
  obtain ⟨_,_,a₁,a₂,sa⟩ := vv
  obtain ⟨_,_,b₁,b₂,sb⟩ := yy
  obtain ⟨_,_,c₁,c₂,sc⟩ := vy
  obtain ⟨_,_,d₁,d₂,sd⟩ := yv
  exact hk_gap_add w (hk_read_gap w idx a₁ b₁ c₁ d₁) (hk_read_gap w idx a₂ b₂ c₂ d₂)
    sa sb sc sd Iff.rfl

/-- Replacing names of the weighted entries preserves every reading. -/
theorem hk_read_change (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (same : ∀ j, I j → HKRow Q e o A B j) (ac : HTRead Q e o F A C a)
    (bc : HTRead Q e o F B C b) : SameRow Q a b := by
  obtain ⟨ra,rc⟩ := hk_weights w ac
  have rb := (hk_weights w bc).1
  refine idx (fun J G => (∀ j, J j → HKRow Q e o A B j) → ∀ a b,
    HTRead Q e o G A C a → HTRead Q e o G B C b → SameRow Q a b) ?_ ?_ same a b ac bc
  · intro _ _ _ left right
    exact am_trans (hk_empty w left) (am_rev (hk_empty w right))
  intro J G j ih _ all a b left right
  obtain ⟨_,_,first,one,sa⟩ := hk_split w left
  obtain ⟨_,_,second,two,sb⟩ := hk_split w right
  have prev := ih (fun i hi => all i (.inl hi)) _ _ first second
  obtain ⟨x,ax,_⟩ := am_total w ra (A.2 j)
  obtain ⟨y,by',_⟩ := am_total w rb (B.2 j)
  obtain ⟨z,cz,_⟩ := am_total w rc (C.2 j)
  have xy := all j (.inr rfl) x y ax by'
  have last := ap_unique w (ap_compat w (one x z ax cz) xy am_refl am_refl) (two y z by' cz)
  exact (an_group w).single ((ag_rows w prev last am_refl).mp sa) sb

theorem hk_pair_change (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (same : HKSame Q e o I V Y) (vw : HTPair Q e o F V W a)
    (yw : HTPair Q e o F Y W b) : SameRow Q a b := by
  obtain ⟨_,_,low,high,add⟩ := vw
  obtain ⟨_,_,low',high',add'⟩ := yw
  exact (an_group w).single ((ag_rows w (hk_read_change w idx same.1 low low')
    (hk_read_change w idx same.2 high high') am_refl).mp add) add'

#print axioms HKRow
#print axioms HKSame
#print axioms HKGap
#print axioms hk_gap_add
#print axioms hk_weights
#print axioms hk_empty
#print axioms hk_split
#print axioms hk_read_gap
#print axioms hk_pair_gap
#print axioms hk_read_change
#print axioms hk_pair_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

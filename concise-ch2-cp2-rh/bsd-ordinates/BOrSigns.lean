import BOrCells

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

/-- Delete each sign separately from the same earlier list. The hit
    count loses one either way. The two index losses have a common
    remainder after the unit step and their quotients add to p. -/
theorem bor_signs (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (list : BVList Q e o A B k F) (pt : BUPoint Q e o A B x y)
    (fresh : BVFresh Q F x) (ny : ¬ SameRow Q y o) (neg : IntrinsicSum Q y z o) :
    BVOutside Q e o (fun p => ∃ c s d u g v i j l m a b r,
      BARead Q e o A B p F c s ∧
      BARead Q e o A B p (BVInsert Q F x y) d u ∧
      BARead Q e o A B p (BVInsert Q F x z) g v ∧
      IntrinsicSum Q d e c ∧ IntrinsicSum Q g e c ∧ SameRow Q d g ∧
      IntrinsicSum Q u i s ∧ IntrinsicSum Q v j s ∧ ¬ SameRow Q u v ∧
      BVCell Q e o p x y i ∧ BVCell Q e o p x z j ∧ ¬ SameRow Q i j ∧
      IntrinsicSum Q l e i ∧ IntrinsicSum Q m e j ∧
      CountDivision Q e o p l b a ∧ CountDivision Q e o p m r a ∧ IntrinsicSum Q b r p ∧
      Smaller Q e o b p ∧ Smaller Q e o r p ∧ BVAt Q e o p y b ∧ BVAt Q e o p z r) := by
  have other := bcu_reverse w pt neg
  have cuts := bv_join w (ba_remove w hA hB list pt fresh) (ba_remove w hA hB list other fresh)
  refine bv_map (bv_join w cuts (bv_join w (bv_loss w hA hB list) (ba_cells w pt other))) ?_
  rintro p hp ⟨⟨first,second⟩,loss,cells⟩
  obtain ⟨N,grid,_⟩ := bu_count w hA hB hp
  obtain ⟨_,⟨h,c,s,pp,read,_⟩,_⟩ := loss N grid
  have old : BARead Q e o A B p F c s := ⟨h,pp,read⟩
  obtain ⟨d,u,i,left,yi,dc,ui⟩ := first c s old
  obtain ⟨g,v,j,right,zj,gc,vj⟩ := second c s old
  have diff : ¬ SameRow Q i j := by
    intro ij
    have yz := ((cells i j yi zj).mp ij).2
    obtain ⟨n,two⟩ := (an_group w).reversible.toProbeSum.total e e
    have dbl := (ri_double w two).mpr ((ag_rows w am_refl (am_rev yz) am_refl).mp neg)
    exact ny (((am_zero w dbl).mp am_refl).resolve_left (ri_two_live w two))
  obtain ⟨l,m,a,b,r,both⟩ := bor_cells w hp neg yi zj diff
  exact ⟨c,s,d,u,g,v,i,j,l,m,a,b,r,old,left,right,dc,gc,rc_injective w dc gc am_refl,
    ui,vj,fun uv => diff ((an_group w).cancel ((ag_rows w uv am_refl am_refl).mp ui) vj am_refl),
    yi,zj,diff,both⟩

#print axioms bor_signs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import BYsJoint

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

/-- Compare two extensions to the same size. The old complement is c,
    the two new complements are d and v on the same row. One grid count
    and one set of signed balances serve all three. -/
def BYsCommon (Q : X → X → Prop) (e o A B h n l N : X)
    (G H I : X → X → Prop) (p : X) : Prop :=
  ¬ CountDvd Q e o p h ∧
  (∃ m k b c d v r s a t, am_mul Q e o p p m ∧ am_mul Q e o p p k ∧
    am_mul Q e o p p b ∧ SameRow Q m k ∧ SameRow Q m b ∧
    CountRead Q e o (BVLeft Q e o A B p G) m c r ∧
    CountRead Q e o (BVLeft Q e o A B p H) k d s ∧
    CountRead Q e o (BVLeft Q e o A B p I) b v a ∧ SameRow Q d v ∧
    BUCount Q e o A B p t ∧ IntrinsicSum Q c n t ∧
    IntrinsicSum Q d N t ∧ IntrinsicSum Q v N t ∧ IntrinsicSum Q d l c ∧
    IntrinsicSum Q v l c ∧ BCuBalance Q e o A B h p t) ∧ BYrIncrement Q e o A B h p

theorem bys_common (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (one : BVOutside Q e o (BYrChange Q e o A B h n l N G H))
    (two : BVOutside Q e o (BYrChange Q e o A B h n l N G I)) :
    BVOutside Q e o (BYsCommon Q e o A B h n l N G H I) := by
  refine bv_map (bv_join w one two) ?_
  rintro p hp ⟨⟨keep,⟨m,k,c,d,r,s,t,pm,pk,mk,old,left,grid,cn,dN,dl,bal⟩,inc⟩,
    _,⟨_,b,_,v,_,a,u,_,pb,_,_,right,other,_,vN,_,_⟩,_⟩
  obtain ⟨_,_,_,uniq⟩ := bu_count w hA hB hp
  have ut := am_trans (am_rev (uniq p u am_refl other)) (uniq p t am_refl grid)
  have vt := (ag_rows w am_refl am_refl ut).mp vN
  have dv := (an_group w).cancel (an_swap w dN) (an_swap w vt) am_refl
  exact ⟨keep,⟨m,k,b,c,d,v,r,s,a,t,pm,pk,pb,mk,am_congr w pm pb am_refl am_refl,
    old,left,right,dv,grid,cn,dN,vt,dl,(ag_rows w dv am_refl am_refl).mp dl,bal⟩,inc⟩

#print axioms BYsCommon
#print axioms bys_common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

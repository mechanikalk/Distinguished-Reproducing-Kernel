import BYrIncrement
import BYrCount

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

/-- With the grid held fixed, the extra marks are taken exactly from
    the previously unmarked cells. Read the actual signed change there. -/
def BYrChange (Q : X → X → Prop) (e o A B h n l N : X)
    (F G : X → X → Prop) (p : X) : Prop :=
  ¬ CountDvd Q e o p h ∧
  (∃ m k c d r s t, am_mul Q e o p p m ∧ am_mul Q e o p p k ∧ SameRow Q m k ∧
    CountRead Q e o (BVLeft Q e o A B p F) m c r ∧
    CountRead Q e o (BVLeft Q e o A B p G) k d s ∧ BUCount Q e o A B p t ∧
    IntrinsicSum Q c n t ∧ IntrinsicSum Q d N t ∧ IntrinsicSum Q d l c ∧
    BCuBalance Q e o A B h p t) ∧ BYrIncrement Q e o A B h p

theorem byr_change (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (old : BCuList Q e o A B i F) (ie : IntrinsicSum Q i e n)
    (next : BCuList Q e o A B j G) (je : IntrinsicSum Q j e N)
    (ln : IntrinsicSum Q l n N) :
    BVOutside Q e o (BYrChange Q e o A B h n l N F G) := by
  have law := bu_reading w hA hB mask
  have hh := ((bu_mask w hA hB).2 h mask).1
  refine bv_map (bv_join w (bv_keep hh nh) (bv_join w
    (bcu_loss_count w hA hB old ie) (bcu_loss_count w hA hB next je))) ?_
  rintro p hp ⟨keep,⟨m,c,r,t,pm,left,grid,cn⟩,k,d,s,u,pk,right,grid',dn⟩
  obtain ⟨_,_,_,uniq⟩ := bu_count w hA hB hp
  have tu := am_trans (am_rev (uniq p t am_refl grid)) (uniq p u am_refl grid')
  have dt := (ag_rows w am_refl am_refl (am_rev tu)).mp dn
  have grp := an_group w
  obtain ⟨v,dl⟩ := grp.reversible.toProbeSum.total d l
  have vc := grp.cancel (an_swap w (defect_assoc w dl ln dt)) (an_swap w cn) am_refl
  have same := bcu_balance w hA hB mask hp keep grid
  exact ⟨keep,⟨m,k,c,d,r,s,t,pm,pk,am_congr w pm pk am_refl am_refl,left,right,grid,
    cn,dt,(ag_rows w am_refl am_refl vc).mp dl,same⟩,byr_increment w law hp same⟩

#print axioms BYrChange
#print axioms byr_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

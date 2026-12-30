import BYiLate
import BBMiddle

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

/-- A bound on doubled spacings. It may depend on the magnification,
    but must be set before the prefix to exclude. The support may
    still depend on the endpoint and orientation. -/
def BYiBound (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
    ∃ r, rc_count Q e o r ∧ ¬ SameRow Q r o ∧
    ∀ l, rc_count Q e o l → ∃ d b, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ rc_count Q e o b ∧
    ∀ n s g j, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      am_mul Q e o n n s → am_mul Q e o r s g → (SameRow Q j m ∨ IntrinsicSum Q j m o) →
      ∃ h v t, rc_count Q e o h ∧ ¬ SameRow Q h o ∧ BACovers Q e o l h ∧
        BOScan Q e o (BSpRough Q e o h (BAOnes Q e)) o h v ∧
        am_mul Q e o v d t ∧ Within Q e o h t ∧
        ∀ p A, BYiRun Q e o F n h j p A → Within Q e o A g

theorem byi_down (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (thin : BOThin Q e o (BODiv Q e o F)) (bound : BYiBound Q e o F) :
    BOThin Q e o F := by
  intro m hm nm
  obtain ⟨r,hr,nr,each⟩ := bound m hm nm
  obtain ⟨l,hl,_,finite⟩ := byi_force w data hr nr (count_one w)
  obtain ⟨d,b,hd,nd,hb,cap⟩ := each l hl
  obtain ⟨a,ha,late⟩ := byi_late w data thin finite m d hm nm hd nd
  obtain ⟨c,hc,both⟩ := bb_middle_after w ha hb
  refine ⟨c,hc,?_⟩
  intro n u x s hn nz cn total mu nn
  obtain ⟨an',bn,_⟩ := both n cn
  obtain ⟨g,_,rs⟩ := cd_mul w hr (count_mul w hn hn nn)
  rcases late n u x s g hn nz an' total mu nn rs with ok|⟨k,j,_,km,kj,_,_,all⟩
  · exact ok
  have jm : SameRow Q j m ∨ IntrinsicSum Q j m o := by
    rcases km with eq|neg
    · exact .inr (an_swap w ((ag_rows w eq am_refl am_refl).mp kj))
    exact .inl ((an_group w).cancel kj neg am_refl)
  obtain ⟨h,v,t,hh,nh,cover,scan,vd,ht,small⟩ := cap n s g j hn nz bn nn rs jm
  obtain ⟨p,A,run,high⟩ := all h v t hh nh cover scan vd ht
  exact (read_no_back w high (small p A run)).elim

#print axioms BYiBound
#print axioms byi_down
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

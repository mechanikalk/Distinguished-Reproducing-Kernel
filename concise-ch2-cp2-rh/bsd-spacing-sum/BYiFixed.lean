import BYiLate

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

/-- At a fixed admissible support no density condition remains.
    The only alternatives concern the original signed readings. -/
def BYiFixed (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (r h : X) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
    ∃ b, rc_count Q e o b ∧ ∀ n u x s g, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      BOTotal Q e o F n u → am_mul Q e o m u x → am_mul Q e o n n s → am_mul Q e o r s g →
      Box Q e o x s ∨
      ∃ k j y p A, (SameRow Q k m ∨ IntrinsicSum Q k m o) ∧ IntrinsicSum Q k j o ∧
        am_mul Q e o k u y ∧ Smaller Q e o s y ∧ BYiRun Q e o F n h j p A ∧ Smaller Q e o g A

theorem byi_fixed (w : rw_marked Q e o f M D P) (late : BYiLate Q e o F r l)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) (cover : BACovers Q e o l h) :
    BYiFixed Q e o F r h := by
  intro m hm nm
  obtain ⟨b,hb,test⟩ := late m h hm nm hh nh
  obtain ⟨v,cnt⟩ := bo_exists w (bsp_rough_data w (ba_ones w) hh nh) (rc_null am_refl) hh
  obtain ⟨hv,nv⟩ := bge_scan w hh nh cnt
  obtain ⟨t,_,vh⟩ := cd_mul w hv hh
  have ht := be_mono w hh (be_pos w hv nv) (am_one_right w (cd_axis w hh)) (aq_comm w vh (cd_axis w hh))
  refine ⟨b,hb,?_⟩
  intro n u x s g hn nz bn total mu nn rs
  rcases test n u x s g hn nz bn total mu nn rs with ok|⟨k,j,y,km,kj,ku,big,force⟩
  · exact .inl ok
  obtain ⟨p,A,run,high⟩ := force h v t hh nh cover cnt vh ht
  exact .inr ⟨k,j,y,p,A,km,kj,ku,big,run,high⟩

#print axioms BYiFixed
#print axioms byi_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

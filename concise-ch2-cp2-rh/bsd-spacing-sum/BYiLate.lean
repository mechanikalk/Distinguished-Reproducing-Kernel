import BYiFinite
import BYiFilter
import BYbSignStep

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

/-- One cutoff precedes every permitted change to the surviving
    spacings. Even the sign of the failure is fixed before the change. -/
def BYiLate (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (r l : X) : Prop :=
  ∀ m d, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o d → ¬ SameRow Q d o →
    ∃ b, rc_count Q e o b ∧ ∀ n u x s g, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      BOTotal Q e o F n u → am_mul Q e o m u x → am_mul Q e o n n s → am_mul Q e o r s g →
      Box Q e o x s ∨
      ∃ k j y, (SameRow Q k m ∨ IntrinsicSum Q k m o) ∧ IntrinsicSum Q k j o ∧
        am_mul Q e o k u y ∧ Smaller Q e o s y ∧
        ∀ h v t, rc_count Q e o h → ¬ SameRow Q h o → BACovers Q e o l h →
          BOScan Q e o (BSpRough Q e o h (BAOnes Q e)) o h v →
          am_mul Q e o v d t → Within Q e o h t →
          ∃ p A, BYiRun Q e o F n h j p A ∧ Smaller Q e o g A

theorem byi_late (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (thin : BOThin Q e o (BODiv Q e o F)) (finite : BYiFinite Q e o F r l) :
    BYiLate Q e o F r l := by
  intro m d hm nm hd nd
  have grp := an_group w
  obtain ⟨a,mm⟩ := grp.reversible.toProbeSum.total m m
  have ha := count_add w hm hm mm
  have na := (ro_rise w (roc_nonnegative w hm) ⟨roc_nonnegative w hm,nm⟩ mm).2
  obtain ⟨b,hb,all⟩ := byi_filter w data thin ha na hd nd
  refine ⟨b,hb,?_⟩
  intro n u x s g hn nz bn read mu nn rs
  obtain ⟨k,y,km,ku,hy⟩ := byb_sign_start w hm (bo_signed w (bo_sum_data w data) read)
  rcases bds_bound w (.inl hy) (count_mul w hn hn nn) with big|ys
  · obtain ⟨j,kj⟩ := grp.reversible.onto k o
    refine .inr ⟨k,j,y,km,kj,ku,big,?_⟩
    intro h v t hh nh cover count vd ht
    have out := bds_data w (bsp_rough_data w (ba_ones w) hh nh) data
    obtain ⟨z,filtered⟩ := bo_exists w (bo_sum_data w out) (rc_null am_refl) hn
    obtain ⟨Z,az,_⟩ := am_total w (cd_axis w ha) z
    exact finite h hh nh cover m n u s k j y g a z Z hm hn nz read nn km kj ku big rs mm filtered az
      (all n h v t z Z s hn nz bn hh nh count vd ht filtered az nn)
  refine .inl ⟨y,hy,ys,?_⟩
  rcases km with eq|neg
  · exact .inl (am_rev (am_congr w ku mu eq am_refl))
  exact .inr (ad_right w grp neg ku mu am_zero_left)

#print axioms BYiLate
#print axioms byi_late
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

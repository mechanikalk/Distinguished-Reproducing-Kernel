import BPtPole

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

/-- A fixed rational difference which is not whole forces
    separation by a fixed fraction of the prime, in either order.
    The exceptional primes are chosen before both representatives. -/
theorem bpt_spread (w : rw_marked Q e o f M D P)
    (ry : ZRational Q e o y) (rz : ZRational Q e o z)
    (zv : IntrinsicSum Q z v y) (nv : ¬ Whole Q e o v) :
    ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ BVOutside Q e o (fun p =>
      ∀ c r d j, BVAt Q e o p y c → BVAt Q e o p z r →
        rc_count Q e o d → (IntrinsicSum Q c d r ∨ IntrinsicSum Q r d c) →
        am_mul Q e o k d j → Within Q e o p j) := by
  have grp := an_group w
  obtain ⟨g,u,hg,ng,hu,gv⟩ := zr_sub w ry rz zv
  obtain ⟨l,vl⟩ := grp.reversible.onto v o
  obtain ⟨a,gl,_⟩ := am_total w (cd_axis w hg) l
  have ua := ag_distrib w vl gv gl (am_zero_right w (cd_axis w hg))
  have nl : ¬ Whole Q e o l := fun hl => nv (whole_neg w hl (an_swap w vl))
  obtain ⟨k,gg⟩ := grp.reversible.toProbeSum.total g g
  have nk : ¬ SameRow Q k o := fun ko => ng (ro_proper w
    (roc_nonnegative w hg) (roc_nonnegative w hg) ((ag_rows w am_refl am_refl ko).mp gg)).1
  refine ⟨k,count_add w hg hg gg,nk,bv_map (bv_join w (bor_proportion w hg ng hu gv nv)
    (bor_proportion w hg ng (whole_neg w hu ua) gl nl)) ?_⟩
  rintro p hp ⟨pos,neg⟩ c r d j yc zr hd order kd
  obtain ⟨m,_,gd⟩ := cd_mul w hg hd
  have mm := ad_right w grp gg gd gd kd
  rcases order with cd|rd
  · exact neg d m j hd (bv_diff w hp yc zr (ro_back w zv vl) cd) gd mm
  exact pos d m j hd (bv_diff w hp zr yc zv rd) gd mm

#print axioms bpt_spread
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

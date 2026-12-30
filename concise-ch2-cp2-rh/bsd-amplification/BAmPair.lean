import BAmFixed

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

/-- Read the ordinate at a specified predecessor of a marked cell. -/
theorem bam_cell (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (cell : BVCell Q e o p x y t)
    (lt : IntrinsicSum Q l e t) (div : CountDivision Q e o p l b a) :
    BVAt Q e o p y b := by
  obtain ⟨h,c,⟨n,nt,hc,hh,small,m,pc,mh⟩,_,_,_,yc⟩ := cell
  have nl := rc_injective w nt lt am_refl
  have alt : CountDivision Q e o p l c h :=
    ⟨hc,hh,small,m,pc,(ag_rows w am_refl am_refl nl).mp mh⟩
  exact bv_at_move w yc am_refl (residue_unique w hp.1 alt div).1

/-- A single bound works on both signs of one fixed point.
    It applies at every prime outside one finite exception for
    the chosen threshold. -/
theorem bam_pair (w : rw_marked Q e o f M D P)
    (pt : BUPoint Q e o A B x y) (ny : ¬ Whole Q e o y) (neg : IntrinsicSum Q y z o)
    (pair : ∀ t, rc_count Q e o t → BVOutside Q e o (fun p =>
      ∃ b r a l m i₁ j₁, Within Q e o t b ∧ Within Q e o t r ∧ IntrinsicSum Q b r p ∧
        IntrinsicSum Q l e i₁ ∧ IntrinsicSum Q m e j₁ ∧
        BVCell Q e o p x y i₁ ∧ BVCell Q e o p x z j₁ ∧ ¬ SameRow Q i₁ j₁ ∧
        BOrLoss Q e o A B h F G b p a l ∧ BOrLoss Q e o A B h F G r p a m)) :
    ∃ k, rc_count Q e o k ∧ ∀ t, rc_count Q e o t → BVOutside Q e o (fun p =>
        ∃ b r a l m i₁ j₁, Within Q e o t b ∧ Within Q e o t r ∧ IntrinsicSum Q b r p ∧
          IntrinsicSum Q l e i₁ ∧ IntrinsicSum Q m e j₁ ∧
          BVCell Q e o p x y i₁ ∧ BVCell Q e o p x z j₁ ∧ ¬ SameRow Q i₁ j₁ ∧
          BOrLoss Q e o A B h F G b p a l ∧ BOrLoss Q e o A B h F G r p a m ∧
          (∀ u v, rc_count Q e o u → am_mul Q e o u b v → Within Q e o v p → Within Q e o u k) ∧
          (∀ u v, rc_count Q e o u → am_mul Q e o u r v → Within Q e o v p → Within Q e o u k)) := by
  obtain ⟨d,u,hd,nd,hu,dy⟩ := pt.2.1
  obtain ⟨v,dz,_⟩ := am_total w (cd_axis w hd) z
  have uv := ag_distrib w neg dy dz (am_zero_right w (cd_axis w hd))
  have nz : ¬ Whole Q e o z := fun hz => ny (whole_neg w hz (an_swap w neg))
  obtain ⟨k,dd⟩ := (an_group w).reversible.toProbeSum.total d d
  have first := bam_fixed w ny d u k hd nd hu dy dd
  have other := bam_fixed w nz d v k hd nd (whole_neg w hu uv) dz dd
  refine ⟨k,count_add w hd hd dd,?_⟩
  intro t ht
  refine bv_map (bv_join w (pair t ht) (bv_join w first other)) ?_
  rintro p hp ⟨⟨b,r,a,l,m,i₁,j₁,tb,tr,br,li,mj,yi,zj,diff,left,right⟩,hi,hj⟩
  have lb := left.2.2.2.1
  have mr := right.2.2.2.1
  exact ⟨b,r,a,l,m,i₁,j₁,tb,tr,br,li,mj,yi,zj,diff,left,right,
    fun u v => hi b u v lb.1 (bam_cell w hp yi li lb),
    fun u v => hj r u v mr.1 (bam_cell w hp zj mj mr)⟩

#print axioms bam_cell
#print axioms bam_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

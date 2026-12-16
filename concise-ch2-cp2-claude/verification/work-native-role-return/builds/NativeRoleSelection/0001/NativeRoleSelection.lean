import NativeRoleLeast

/-! A single diagonal entry passes the scan precisely when the whole cubic table is present. The minimality test removes every other degree. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

theorem DiagonalClosed.return_iff (g : DiagonalClosed Q K e f o) :
    HasReturn Q K e f o ↔ Subtable (Renew Q e f o) K := by
  refine ⟨fun v => (renew_observed g.tests).least ⟨g,v⟩,fun sub => ?_⟩
  obtain ⟨v,t,k,w⟩ := renew_returning g.tests
  exact ⟨t,sub e e t k,(g.1.table t).mpr ((v.1.table t).mp w)⟩

theorem second_point (p : Spine Q e f o) (two : Plus Q e f e e h) :
    SuccessorPoint Q e h :=
  ⟨e,depth_unit p,(p.incidence.projective_plus p.moves _ _ _).mpr two⟩

theorem third_point (p : Spine Q e f o) (two : Plus Q e f e e h) (three : Plus Q e f h e j) :
    SuccessorPoint Q e j :=
  ⟨h,mark_add p (depth_unit p) (depth_unit p) two,(p.incidence.projective_plus p.moves _ _ _).mpr three⟩

theorem third_renew (d : DualTests Q e f o) (two : Plus Q e f e e h) (three : Plus Q e f h e j) :
    Agree (AtIndex Q e f o j) (Renew Q e f o) := by
  have m := third_point d.1.geometry.spine two three
  have s := at_index d m
  exact (renew_fixed s).mpr ((degree_selection s two m (fun _ _ _ => Iff.rfl)).mpr three)

theorem DiagonalClosed.cubic (g : DiagonalClosed Q K e f o)
    (two : Plus Q e f e e h) (three : Plus Q e f h e j) :
    HasReturn Q K e f o ↔ ChosenDegree Q K e f o j := by
  have eq := third_renew g.tests two three
  apply g.return_iff.trans
  apply Iff.trans _ (g.member (third_point g.1.spine two three)).symm
  exact ⟨fun sub x y z k => sub x y z ((eq x y z).mp k),
    fun sub x y z k => sub x y z ((eq x y z).mpr k)⟩

theorem union_return_iff (d : DualTests Q e f o) (two : Plus Q e f e e h)
    (three : Plus Q e f h e j) {J : X → Prop} (m : Degrees Q e J)
    (v : Agree K (PowerUnion Q e f o J)) : HasReturn Q K e f o ↔ J j :=
  ((union_diagonal d m v).cubic two three).trans (degree_of_union d m v j)

theorem least_degree_iff (d : DualTests Q e f o) (two : Plus Q e f e e h)
    (three : Plus Q e f h e j) {J : X → Prop} (m : Degrees Q e J)
    (v : Agree K (PowerUnion Q e f o J)) :
    MinimalReturn Q K e f o ↔ ∀ u, J u ↔ u=j := by
  have eq := third_renew d two three
  have mj := third_point d.1.geometry.spine two three
  have small : Degrees Q e (fun i => i=j) := ⟨⟨j,rfl⟩,fun i h => h.symm ▸ mj⟩
  constructor
  · intro w
    have q := (minimal_observed_iff.mp w).1.renew
    have one : Agree K (PowerUnion Q e f o (fun i => i=j)) := by
      intro x y z
      apply (q x y z).trans
      apply (eq x y z).symm.trans
      exact ⟨fun a => ⟨j,rfl,a⟩,fun ⟨_,rfl,a⟩ => a⟩
    exact union_unique d m small v one
  intro single
  have g := union_diagonal d m v
  have r : Returning Q K e f o :=
    ⟨g,(union_return_iff d two three m v).mpr ((single j).mpr rfl)⟩
  refine ⟨r,fun L s _ x y z k => ?_⟩
  obtain ⟨u,l,b⟩ := (v x y z).mp k
  obtain rfl := (single u).mp l
  exact (renew_observed d).least s x y z ((eq x y z).mp b)

#print axioms DiagonalClosed.return_iff
#print axioms second_point
#print axioms third_point
#print axioms third_renew
#print axioms DiagonalClosed.cubic
#print axioms union_return_iff
#print axioms least_degree_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

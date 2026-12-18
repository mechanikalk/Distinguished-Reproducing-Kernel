import RHNineMotion
import RHFrameUnit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

namespace Nine


variable {s b c : Bool} {x y u v k t : Pt} {H G : Pt → Pt → Prop}

theorem nine_swap (q : Links (table s) x y) : Links (table s) y x :=
  nine_link.mpr ((dot_comm y x).trans (nine_link.mp q))

theorem pair_swap (p : pmv_pair (Links (table s)) H G) :
    pmv_pair (Links (table s)) G H :=
  ⟨p.2.1,p.1,fun {_ _ _ _} xu yv q => nine_swap (p.2.2 yv xu (nine_swap q))⟩

theorem nine_origin (s : Bool) (x : Pt) : ¬ Links (table s) O x :=
  fun h => (show F.z ≠ target s from by cases s <;> decide) (nine_link.mp h)

theorem pair_origin (p : pmv_pair (Links (table s)) H G) (step : H O u) : u=O := by
  have a (k : Pt) (nk : k ≠ O) : u=O ∨ k=u ∨ u=scale .m k :=
    nine_along nk (frame_direction.mpr ((p.1.2.2 step k).mp
      (frame_direction.mp (.inr (fun ⟨t,_,ot⟩ => nine_origin s t ot)))))
  apply Prod.ext
  · rcases a J (by decide) with rfl|eq|eq
    · rfl
    · rw [← eq]; rfl
    rw [eq]; rfl
  rcases a I (by decide) with rfl|eq|eq
  · rfl
  · rw [← eq]; rfl
  rw [eq]; rfl

theorem mate_hit (s : Bool) (x : Pt) :
    x=O ∨ dot x (scale (times (target s) (dot x x)) x) = target s := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> cases s <;> decide

/-- Each image lies on the original line. Contact excludes collapse to zero. -/
theorem one_sign (p : pmv_pair (Links (table s)) H G) (step : H x u) :
    ∃ b, u=scale (signed b .p) x := by
  rcases Decidable.em (x=O) with rfl|nx
  · exact ⟨false,pair_origin p step⟩
  have al := (p.1.2.2 step x).mp (rw_align (.inl rfl))
  rcases nine_along nx (frame_direction.mpr al) with rfl|same|opp
  · obtain ⟨v,tv⟩ := p.2.1.1 (scale (times (target s) (dot x x)) x)
    exact (nine_origin s v (p.2.2 step tv (nine_link.mpr ((mate_hit s x).resolve_left nx)))).elim
  · exact ⟨false,same.symm⟩
  exact ⟨true,opp⟩

theorem dot_twice (x y : Pt) (a d : F) :
    dot (scale a x) (scale d y) = times d (times a (dot x y)) := by
  rw [dot_scale, dot_comm (scale a x), dot_scale, dot_comm y]

theorem paired_sign (p : pmv_pair (Links (table s)) H G)
    (hx : H x (scale (signed b .p) x)) (gy : G y (scale (signed c .p) y))
    (xy : dot x y = target s) : b=c := by
  have test := nine_link.mp (p.2.2 hx gy (nine_link.mpr xy))
  rw [dot_twice,xy] at test
  revert test
  cases b <;> cases c <;> cases s <;> decide

theorem common_sign (p : pmv_pair (Links (table s)) H G)
    (start : H k (scale (signed b .p) k)) (step : H x u)
    (kt : dot k t=target s) (xt : dot x t=target s) : u=scale (signed b .p) x := by
  obtain ⟨c,rfl⟩ := one_sign p step
  obtain ⟨v,tv⟩ := p.2.1.1 t
  obtain ⟨d,rfl⟩ := one_sign (pair_swap p) tv
  have eq := (paired_sign p step tv xt).trans (paired_sign p start tv kt).symm
  subst c
  rfl

theorem common_axes (s : Bool) (x : Pt) :
    x=O ∨ (dot I (meet s I x)=target s ∧ dot x (meet s I x)=target s) ∨
      (dot J (meet s J x)=target s ∧ dot x (meet s J x)=target s) := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> cases s <;> decide

theorem uniform_sign (p : pmv_pair (Links (table s)) H G) :
    ∃ b, ∀ x u, H x u → u=scale (signed b .p) x := by
  obtain ⟨i,hi⟩ := p.1.1 I
  obtain ⟨b,rfl⟩ := one_sign p hi
  obtain ⟨j,hj⟩ := p.1.1 J
  have eq := common_sign p hi hj (dot_i (target s,target s)) (dot_j _)
  subst j
  refine ⟨b,?_⟩
  intro x u step
  rcases common_axes s x with rfl|⟨a,d⟩|⟨a,d⟩
  · exact (pair_origin p step).trans (scale_zero _).symm
  · exact common_sign p hi step a d
  exact common_sign p hj step a d

/-- The two motions have one and the same sign on the entire plane. -/
theorem nine_signs (p : pmv_pair (Links (table s)) H G) :
    ∃ b, (∀ x u, H x u → u=scale (signed b .p) x) ∧
      (∀ y v, G y v → v=scale (signed b .p) y) := by
  obtain ⟨b,h⟩ := uniform_sign p
  obtain ⟨c,g⟩ := uniform_sign (pair_swap p)
  obtain ⟨i,hi⟩ := p.1.1 I
  obtain ⟨j,gj⟩ := p.2.1.1 (axis (target s))
  rw [h _ _ hi] at hi
  rw [g _ _ gj] at gj
  have eq := paired_sign p hi gj (dot_i _)
  subst c
  exact ⟨b,h,g⟩

#print axioms nine_swap
#print axioms pair_swap
#print axioms nine_origin
#print axioms pair_origin
#print axioms mate_hit
#print axioms one_sign
#print axioms dot_twice
#print axioms paired_sign
#print axioms common_sign
#print axioms common_axes
#print axioms uniform_sign
#print axioms nine_signs
end Nine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

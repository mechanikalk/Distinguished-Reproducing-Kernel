import NativeCompleteFree

/-! The constant origin row identifies the unit. The diagonal entry at that unit records the common endpoint. -/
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


variable {M N : X → X → Prop} {h : X}

theorem UnrestrictedTest.diagonal_comm (u : UnrestrictedTest K e f o) :
    Abelian (KernelEdges K) e f := by
  have p := u.loose.spine u.active
  obtain ⟨⟨_,_,_,_,_,_,M,x,m,me,mx,hit⟩,d⟩ := u.tests
  have a : Anchor (KernelEdges K) e := ⟨o,x,p.origin,(p.low x).mpr (flip (m.stays mx)),
    negate_reverse p (along_adds p p.upright m me mx),hit⟩
  exact fun {_ _ _} k => (dilation_abelian p a).mp d k

theorem PanelTrack.unit_factor (p : Spine Q e f o) (comm : Abelian Q e f)
    (r : PanelTrack Q e f o e h z t) : z=e := by
  refine r (fun x _ => x=e) rfl ?_
  intro x _ _ _ ih m _
  subst x
  exact p.incidence.rays.single ((panel_product p comm).mp m)
    (p.unit_right (show Radial Q e e from .inl rfl))

theorem PanelTrack.same_factors (p : Spine Q e f o) (comm : Abelian Q e f)
    (r : PanelTrack Q e f o h h z t) : z=t := by
  refine r Eq rfl ?_
  rintro _ _ _ _ rfl m n
  exact p.incidence.rays.single ((panel_product p comm).mp m) ((panel_product p comm).mp n)

theorem UnrestrictedRun.origin (u : UnrestrictedTest K e f o)
    (r : UnrestrictedRun K e f o M h t) (z : X) : ConstantRow K o z ↔ z=e := by
  have p := u.loose.spine u.active
  have stay := panel_left p (p.unit_left (show Radial (KernelEdges K) e e from .inl rfl))
  obtain ⟨_,me,_,clock,rule⟩ := r
  refine (observed_origin u.2.2.2.2.2.2.1 p.origin).symm.trans
    ((rule o e (zero_axis p.origin) me z).trans ?_)
  exact ⟨PanelTrack.unit_factor p u.diagonal_comm,fun eq => eq.symm ▸ clock.loops stay stay⟩

theorem UnrestrictedRun.diagonal (u : UnrestrictedTest K e f o)
    (r : UnrestrictedRun K e f o M h t) (z : X) : K e e z ↔ z=t := by
  have observed := observed_at (r.origin u) e z
  obtain ⟨_,_,mh,clock,rule⟩ := r
  refine observed.symm.trans ((rule e h (.inl rfl) mh z).trans ?_)
  exact ⟨PanelTrack.same_factors (u.loose.spine u.active) u.diagonal_comm,
    fun eq => eq.symm ▸ clock.diagonal⟩

theorem UnrestrictedRun.same_end (u : UnrestrictedTest K e f o)
    (r : UnrestrictedRun K e f o M h t) (s : UnrestrictedRun K e f o N k w) : t=w :=
  (s.diagonal u t).mp ((r.diagonal u t).mpr rfl)

#print axioms UnrestrictedTest.diagonal_comm
#print axioms PanelTrack.unit_factor
#print axioms PanelTrack.same_factors
#print axioms UnrestrictedRun.origin
#print axioms UnrestrictedRun.diagonal
#print axioms UnrestrictedRun.same_end
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

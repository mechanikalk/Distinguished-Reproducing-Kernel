import RHNormalizeCriterion
import RHNineClosure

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

open Nine

/-- A path based at I and taking I to its parameter acts by
    a single sign. This uses no normalization hypothesis. -/
theorem normalize_sign {a : Nine.Pt} (ia : ContactPath (Links (table true)) I a I a) :
    ∃ b, ∀ x u, ContactPath (Links (table true)) I a x u → u = scale (signed b .p) x := by
  have nz : a ≠ O := by
    intro eq
    subst a
    rcases ia.2 with ⟨z,_⟩|⟨_,_,_,_,_,s,_,_,_,_,hit⟩
    · exact z I nine_faces.2.2.2
    exact nine_origin true s hit
  have pick : ∃ b, a=scale (signed b .p) I := by
    rcases (nine_along (by decide : I ≠ O) ((ia.1 I).mp (.inl (fun _ => Iff.rfl)))).resolve_left nz with h|h
    · exact ⟨false,h.symm⟩
    exact ⟨true,h⟩
  obtain ⟨b,g⟩ := pick
  let H (x u : Nine.Pt) := u=scale (signed b .p) x
  have m := sign_motion true b
  have p : Contact.Paired (Links (table true)) H H := by
    apply repeat_paired.mpr
    refine ⟨m.1,m.2.1,?_⟩
    rintro x y u v rfl rfl
    exact ⟨fun h => nine_link.mpr ((sign_isometry b x y).trans (nine_link.mp h)),
      fun h => nine_link.mpr ((sign_isometry b x y).symm.trans (nine_link.mp h))⟩
  refine ⟨b,?_⟩
  intro x u path
  have r := incidence_unique (fun _ _ => nine_swap) p g (show H x (scale (signed b .p) x) from rfl) path
  exact (nine_row.mp ((Contact.whole _ _ _).mp r)).symm

/-- The obstruction is at -I. Each sign squares to the identity.
    A double application taking -I to I is therefore impossible. -/
theorem normalize_miss :
    ¬ Normalizes (Links (table true)) := by
  intro rule
  have sym := fun x y => @nine_swap true x y
  have ee := nine_faces.2.2.2
  have n : Links (table true) (scale .m I) (scale .m I) := nine_link.mpr rfl
  obtain ⟨a,v,_,h,xa,ae⟩ := normalize_loop sym rule ee (minus_along true I) n
  obtain ⟨i,ei⟩ := h.1 I
  have eq := normalize_rebase sym (normalize_cover sym rule ee) h ei
  obtain ⟨b,g⟩ := normalize_sign ((eq I i).mpr ei)
  have xx := (g a I ((eq a I).mpr ae)).trans
    ((congrArg (scale (signed b .p)) (g _ _ ((eq _ _).mpr xa))).trans (sign_square b _))
  exact (show I ≠ scale .m I from by decide) xx

/-- Equality of dot products is sufficient for matching all paths.
    The same sign is applied to both first entries. -/
theorem normalize_match {x y p q : Nine.Pt} (eq : dot x y = dot p q) :
    PathMatch (Links (table true)) I x y p q := by
  intro a i j ia xi pj
  obtain ⟨b,g⟩ := normalize_sign ia
  have same (u v : Nine.Pt) : dot (scale (signed b .p) u) v = times (signed b .p) (dot u v) :=
    (dot_comm _ _).trans ((dot_scale v _ u).trans (congrArg (times _) (dot_comm v u)))
  have d : dot i y = dot j q := by
    rw [g _ _ xi,g _ _ pj,same,same,eq]
  exact nine_link.trans (Iff.trans ⟨fun h => d.symm.trans h,fun h => d.trans h⟩ nine_link.symm)

#print axioms normalize_sign
#print axioms normalize_miss
#print axioms normalize_match
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

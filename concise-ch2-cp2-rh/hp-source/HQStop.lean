import HQRead
import HQTrial
import HQArea

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α : Type} {I : α → Prop}
variable {F : (α → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (α → X) → (α → X) → Prop}
variable {R : X → X → X → X → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

/-- Replacing the reading at the join changes one boundary
    comparison. The forced sum is the old diagonal sum. -/
theorem hq_diagonal (w : rw_marked Q e o f M D P)
    (vb : IntrinsicSum Q v b r) (rc : IntrinsicSum Q r c g) :
    IntrinsicSum Q u b o ↔ Diagonal Q u v g c := by
  have grp := an_group w
  have zero := (grp.reversible.toProbeSum.zero (ra_origin w) v).2
  constructor
  · intro ub
    obtain ⟨a,ca⟩ := grp.reversible.onto c u
    exact ⟨a,an_swap w (defect_assoc w rc ca (defect_assoc w vb (an_swap w ub) zero)),ca⟩
  rintro ⟨a,ag,ca⟩
  obtain ⟨t,bu⟩ := grp.reversible.toProbeSum.total b u
  have vt := az_rotate w vb bu (az_rotate w rc ca (an_swap w ag))
  exact an_swap w ((ag_rows w am_refl am_refl (grp.cancel vt zero am_refl)).mp bu)

/-- Clear the endpoint product at the final pair. Its norm is the
    boundary reading that must cancel the scaled outgoing reading. -/
theorem hq_end (w : rw_marked Q e o f M D P) (nq : ¬ SameRow Q q o)
    (norm : NormAt Q e o q m) (qy : am_mul Q e o q y x) (qj : am_mul Q e o q j h) :
    HQEnd Q e o q y j ↔ SameRow Q x o ∧ IntrinsicSum Q m h o := by
  obtain ⟨s,qs,qm⟩ := norm
  have rq := ad_axis w qy
  constructor
  · rintro ⟨yo,t,qt,tj⟩
    have sj := (ag_rows w (am_star_congr w qt qs am_refl) am_refl am_refl).mp tj
    exact ⟨(am_zero w qy).mpr (.inr yo),ag_distrib w sj qm qj (am_zero_right w rq)⟩
  rintro ⟨xo,mh⟩
  obtain ⟨t,sj⟩ := (an_group w).reversible.toProbeSum.total s j
  obtain ⟨a,qt,_⟩ := am_total w rq t
  have blank := (am_zero w qt).mp ((an_group w).single (ag_distrib w sj qm qj qt) mh)
  exact ⟨((am_zero w qy).mp xo).resolve_left nq,s,qs,
    (ag_rows w am_refl am_refl (blank.resolve_left nq)).mp sj⟩

/-- All runs with the same supplied reading pass or fail together.
    This includes the case when the first pass ends at a blank. -/
theorem hq_stop (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (path : WeakString Q e o K L i d q T) (fit : HKFit Q e o K L d I F A T)
    (col : Columns Q e o (Gaussian Q e o i) K L z q u a v g)
    (rep : RepresentsForm Q e o q u a v g T)
    (run : HQRun Q o (HQTrial Q e o K L d I F A) q c y j) :
    HQEnd Q e o q y j ↔ Diagonal Q u v g c := by
  obtain ⟨x,h,r,first,rc,second⟩ := run
  obtain ⟨_,rq,rx,rh,C,one,read⟩ := (hq_trial fit).mp first
  obtain ⟨_,rr,ry,rj,E,two,next⟩ := (hq_trial fit).mp second
  have nq := (string_mark w hi path).2
  obtain ⟨X₁,qx,_⟩ := am_total w rq x
  obtain ⟨H₁,qh,_⟩ := am_total w rq h
  obtain ⟨qv,qg⟩ := weak_second w rep rq rx rh one read qx qh
  have xv := (am_cancel w nq qx qv).mpr am_refl
  have hg := (am_cancel w nq qh qg).mpr am_refl
  obtain ⟨b,xb⟩ := (an_group w).reversible.onto x r
  obtain ⟨Y,qy,_⟩ := am_total w rq y
  obtain ⟨J,qj,_⟩ := am_total w rq j
  obtain ⟨⟨s,t,xu,bv,sum⟩,⟨i',k,xa,bg,pair⟩⟩ :=
    rep x b r y j Y J E rx (az_diff_axis w rx rr xb) xb ry rj two next qy qj
  obtain ⟨_,_,rv,rg,_⟩ := weak_columns_area w hi k' l' col
  obtain ⟨m,norm,positive,area⟩ := hq_area w hi k' l' col
  have both := hq_double w rv rg area positive.2
    ⟨s,t,am_move w xu xv am_refl am_refl,bv,sum⟩
    ⟨i',k,am_move w xa xv am_refl am_refl,bg,pair⟩
  exact (hq_end w nq norm qy qj).trans (both.trans (hq_diagonal w
    ((ag_rows w xv am_refl am_refl).mp xb) ((ag_rows w am_refl am_refl hg).mp rc)))

#print axioms hq_diagonal
#print axioms hq_end
#print axioms hq_stop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

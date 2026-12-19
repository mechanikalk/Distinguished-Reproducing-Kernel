import HQValue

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

/-- A blank upper-right entry makes the final position insensitive
    to the reading supplied at the join, on every actual run. -/
theorem hq_blank (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (path : WeakString Q e o K L i d q T) (fit : HKFit Q e o K L d I F A T)
    (rep : RepresentsForm Q e o q u a v g T) (blank : SameRow Q v o)
    (run : HQRun Q o (HQTrial Q e o K L d I F A) q c y j) :
    SameRow Q y o := by
  obtain ⟨x,h,r,first,_,second⟩ := run
  obtain ⟨_,rq,rx,rh,C,one,read⟩ := (hq_trial fit).mp first
  obtain ⟨_,rr,ry,rj,E,two,next⟩ := (hq_trial fit).mp second
  have nq := (string_mark w hi path).2
  obtain ⟨X₁,qx,_⟩ := am_total w rq x
  obtain ⟨H₁,qh,_⟩ := am_total w rq h
  have qv := (weak_second w rep rq rx rh one read qx qh).1
  have xo := am_trans ((am_cancel w nq qx qv).mpr am_refl) blank
  obtain ⟨b,xb⟩ := (an_group w).reversible.onto x r
  obtain ⟨Y,qy,_⟩ := am_total w rq y
  obtain ⟨J,qj,_⟩ := am_total w rq j
  obtain ⟨⟨_,_,xu,bv,sum⟩,_⟩ :=
    rep x b r y j Y J E rx (az_diff_axis w rx rr xb) xb ry rj two next qy qj
  have to' := (rc_add_zero w ((am_zero w bv).mpr (.inr blank))).mp sum
  exact ((am_zero w qy).mp (am_trans (am_rev to') ((am_zero w xu).mpr (.inl xo)))).resolve_left nq

/-- An observation that misses the source with position alone, while
    the full test recovers a single live row. -/
def HQBlind (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i d q t : X) : Prop :=
  ¬ SameRow Q t o ∧
    ∃ (W : X → X → X → (X → X → X → Prop) → Prop)
      (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
      (A B : X → X → (α → X) → (α → X) → Prop),
      HNCopy Q e o K L i q W I F ι A B ∧
      (∀ c, Aligned Q e c → ∃ y j, HQRun Q o (HQTrial Q e o K L d I F A) q c y j) ∧
      (∀ c y j, HQRun Q o (HQTrial Q e o K L d I F A) q c y j → SameRow Q y o) ∧
      ∀ c, HQRead Q e o (HQTrial Q e o K L d I F A) q c ↔ SameRow Q c t

theorem hq_blind (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (path : WeakString Q e o K L i d q T)
    (col : Columns Q e o (Gaussian Q e o i) K L z q u a o g)
    (rep : RepresentsForm Q e o q u a o g T)
    (diag : Diagonal Q u o g t) (nt : ¬ SameRow Q t o) :
    HQBlind Q e o K L i d q t := by
  obtain ⟨W,word,rfl⟩ := hk_word path
  obtain ⟨α,I,F,ι,A,B,copy⟩ := hn_copy w k' l' hi word
  have fit := copy.2.2.2.2.2.1 d z dd
  obtain ⟨r,_,law⟩ := hq_unique w hi k' l' dd path fit col rep
  have tr := (law t).mp ((hq_value w hi k' l' dd path fit col rep).mpr diag)
  refine ⟨nt,W,α,I,F,ι,A,B,copy,fun _ => hq_run w hi k' l' dd path fit,
    fun _ _ _ => hq_blank w hi path fit rep am_refl,?_⟩
  intro c
  exact (law c).trans ⟨fun cr => am_trans cr (am_rev tr),fun ct => am_trans ct tr⟩

#print axioms hq_blank
#print axioms HQBlind
#print axioms hq_blind
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

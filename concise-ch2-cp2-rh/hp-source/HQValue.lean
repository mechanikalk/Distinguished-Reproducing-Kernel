import HQStop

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

/-- A pair of actual trials for every scalar supplied at the join.
    The final readings have not yet been tested. -/
theorem hq_run (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (path : WeakString Q e o K L i d q T)
    (fit : HKFit Q e o K L d I F A T) (rc : Aligned Q e c) :
    ∃ y j, HQRun Q o (HQTrial Q e o K L d I F A) q c y j := by
  have rq := gaussian_axis w (string_mark w hi path).1
  obtain ⟨x,h,one⟩ := hq_realize w hi k' l' dd path fit (am_null w) rq
  obtain ⟨r,cr⟩ := (an_group w).reversible.onto c h
  have rr := az_diff_axis w rc one.2.2.2.1 cr
  obtain ⟨y,j,two⟩ := hq_realize w hi k' l' dd path fit one.2.2.1 rr
  exact ⟨y,j,x,h,r,one,an_swap w cr,two⟩

theorem hq_value (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (path : WeakString Q e o K L i d q T)
    (fit : HKFit Q e o K L d I F A T)
    (col : Columns Q e o (Gaussian Q e o i) K L z q u a v g)
    (rep : RepresentsForm Q e o q u a v g T) :
    HQRead Q e o (HQTrial Q e o K L d I F A) q c ↔ Diagonal Q u v g c := by
  constructor
  · rintro ⟨y,j,run,stop⟩
    exact (hq_stop w hi k' l' path fit col rep run).mp stop
  intro diag
  obtain ⟨ru,_,rv,rg,_⟩ := weak_columns_area w hi k' l' col
  obtain ⟨b,bg,cb⟩ := id diag
  have rc := az_diff_axis w (az_diff_axis w rg rv (an_swap w bg)) ru (an_swap w cb)
  obtain ⟨y,j,run⟩ := hq_run w hi k' l' dd path fit rc
  exact ⟨y,j,run,(hq_stop w hi k' l' path fit col rep run).mpr diag⟩

/-- One reading is realized, and every representative of this row
    gives exactly the same test. -/
theorem hq_unique (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (path : WeakString Q e o K L i d q T)
    (fit : HKFit Q e o K L d I F A T)
    (col : Columns Q e o (Gaussian Q e o i) K L z q u a v g)
    (rep : RepresentsForm Q e o q u a v g T) :
    ∃ t, HQRead Q e o (HQTrial Q e o K L d I F A) q t ∧
      ∀ c, HQRead Q e o (HQTrial Q e o K L d I F A) q c ↔ SameRow Q c t := by
  obtain ⟨t,tr⟩ := diagonal_total w u v g
  refine ⟨t,(hq_value w hi k' l' dd path fit col rep).mpr tr,?_⟩
  obtain ⟨b,bg,tb⟩ := tr
  intro c
  apply (hq_value w hi k' l' dd path fit col rep).trans
  constructor
  · rintro ⟨k,kg,ck⟩
    have grp := an_group w
    have kb := grp.cancel (an_swap w kg) (an_swap w bg) am_refl
    exact grp.cancel ((ag_rows w kb am_refl am_refl).mp (an_swap w ck)) (an_swap w tb) am_refl
  intro ct
  exact ⟨b,bg,(ag_rows w ct am_refl am_refl).mpr tb⟩

#print axioms hq_run
#print axioms hq_value
#print axioms hq_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

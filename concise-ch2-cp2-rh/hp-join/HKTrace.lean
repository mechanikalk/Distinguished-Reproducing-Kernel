import HKExact
import HJReturn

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

variable {α β : Type} {I : α → Prop} {J : β → Prop}
variable {F : (α → X → Prop) → X → Prop} {G : (β → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (β → X) → (β → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {κ : β} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

variable {ν : α}

/-- Endpoint observation over all orders of the same endpoint.
    A single graph for each word serves every candidate value. -/
def HKEndpoint (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i q h : X) : Prop :=
  ∃ (W : X → X → X → (X → X → X → Prop) → Prop)
    (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι ν : α)
    (A : X → X → (α → X) → (α → X) → Prop),
    HKWord Q e o K L i q W ∧ HKFamily Q e o K L W I F ι ν A ∧ HKValue Q e o I F ν (A o o) h

/-- For a particular order, compare a single fixed action with
    every system of columns that represents that order. -/
theorem hk_diagonal (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (word : HKWord Q e o K L i q W)
    (fam : HKFamily Q e o K L W I F ι ν A)
    (rh : Aligned Q e h) (ih : am_mul Q e o i h d) (dd : am_mul Q e o d d z)
    (col : Columns Q e o (Gaussian Q e o i) K L z q u a v g)
    (rep : RepresentsForm Q e o q u a v g (W d)) :
    HKValue Q e o I F ν (A o o) h ↔ Diagonal Q u v g o :=
  (hk_exact w k' l' fam hi ih rh).trans (joined_mode_iff w hi k' l' dd (hk_at word d) col rep)

/-- Forget the order on both sides. No primality assumption on the
    endpoint. The forward and reverse comparisons use the same string. -/
theorem hk_trace (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (rh : Aligned Q e h) (ih : am_mul Q e o i h d) :
    HKEndpoint Q e o K L i q h ↔ ProbeTrace Q e o K L i d q o := by
  have rd := am_closed w ih rh
  have visible := incidence_probe_iff (q:=q) w hi k' l' rd
  constructor
  · rintro ⟨W,α,I,F,j,k,A,word,fam,val⟩
    obtain ⟨t,⟨u,a,v,g,path,ug⟩,zero⟩ := visible.mpr
      ⟨W d,hk_at word d,(hk_exact w k' l' fam hi ih rh).mp val⟩
    exact ⟨u,a,v,g,path,(ag_rows w am_refl am_refl zero).mp ug⟩
  intro trace
  obtain ⟨T,path,mode⟩ := visible.mp ⟨o,trace,am_refl⟩
  obtain ⟨W,word,rfl⟩ := hk_word path
  obtain ⟨α,I,F,j,k,A,fam,_⟩ := hk_family w k' l' word
  exact ⟨W,α,I,F,j,k,A,word,fam,(hk_exact w k' l' fam hi ih rh).mpr mode⟩

/-- Check the previously derived repetition law on the new actions. -/
theorem hk_pattern (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p)
    (rh : Aligned Q e h) (val : HKEndpoint Q e o K L i p h)
    (pow : rpow_at Q e o p a x) :
    HKEndpoint Q e o K L i x h ↔
      ∃ k b, rc_count Q e o k ∧ IntrinsicSum Q k k b ∧ IntrinsicSum Q b e a := by
  obtain ⟨d,ih,_⟩ := am_total w (turn_axis w hi) h
  obtain ⟨z,dd,_⟩ := am_total w (am_closed w ih rh) d
  obtain ⟨n,pn,_⟩ := gaussian_norm w hi hp.1
  have lead := (hk_trace w k' l' hi rh ih).mp val
  exact (hk_trace w k' l' hi rh ih).trans (hj_odd w k' l' hi hp pn dd lead pow)

#print axioms HKEndpoint
#print axioms hk_diagonal
#print axioms hk_trace
#print axioms hk_pattern
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

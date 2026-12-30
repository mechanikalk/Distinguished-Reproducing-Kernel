import RHProbeSelection
import RHProbeWalk

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

variable {A B C E G H I J N U V W Y Z : X}

/-- Center at the complement of s. The squared shift and the
    Casimir relation are derived inside the proof. -/
theorem probe_critical (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rs : Aligned Q e s) (sa : IntrinsicSum Q s a e) (ad : IntrinsicSum Q a d s)
    (path : ProbeTrace Q e o K L i d x t) (zero : SameRow Q t o) :
    (¬ am_star Q e o s s) ∧ Critical Q e o s := by
  have grp := an_group w
  obtain ⟨q,sq,_⟩ := am_total w rs a
  obtain ⟨u,neg,_⟩ := grp.inverse q
  obtain ⟨v,twice⟩ := grp.reversible.toProbeSum.total u u
  obtain ⟨c,four⟩ := grp.reversible.toProbeSum.total v v
  obtain ⟨z,shift⟩ := grp.reversible.toProbeSum.total c e
  have dd := shift_square w sa sq neg twice four shift ad
  have cs : Casimir Q e o s c := ⟨a,q,u,v,sa,sq,neg,twice,four⟩
  have eq : ∀ x, Gaussian Q e o i x ↔ Gaussian Q e o i x := fun _ => Iff.rfl
  exact (residual_trace w hi eq k' l' cs shift
    ((probe_trace_iff w hi eq k' l' dd).mp path) zero).2

/-- Every prime has a trace zero. Every finite walk with zero trace
    lies on the internal line, in either orientation. -/
theorem prime_probe_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      (∀ s, Aligned Q e s → ∃ a d, IntrinsicSum Q s a e ∧ IntrinsicSum Q a d s) ∧
      (∃ i, Turn Q e o i) ∧ ∀ i, Turn Q e o i →
        (∀ s a d x t, Aligned Q e s → IntrinsicSum Q s a e → IntrinsicSum Q a d s →
          ProbeTrace Q e o K L i d x t → SameRow Q t o →
          (¬ am_star Q e o s s) ∧ Critical Q e o s) ∧
        (∃ p n, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧
          PrimeEquation Q e o i p ∧ NormAt Q e o p n) ∧
        ∀ p n, PrimeEquation Q e o i p → NormAt Q e o p n →
          ∃ s a d, Aligned Q e s ∧ IntrinsicSum Q s a e ∧ IntrinsicSum Q a d s ∧
            ProbeTrace Q e o K L i d p o
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have grp := an_group w
  refine ⟨?_,turn_exists w,?_⟩
  · intro s _
    obtain ⟨a,sa⟩ := grp.reversible.onto s e
    obtain ⟨d,ad⟩ := grp.reversible.onto a s
    exact ⟨a,d,sa,ad⟩
  intro i hi
  obtain ⟨p,n,ei,two,pn,atom⟩ := first_atom w hi
  refine ⟨fun _ _ _ _ _ => probe_critical w hi k' l',
    ⟨p,n,ei,two,(prime_iff_atom w hi).mpr atom,pn⟩,?_⟩
  intro p n hp pn
  have eq : ∀ x, Gaussian Q e o i x ↔ Gaussian Q e o i x := fun _ => Iff.rfl
  obtain ⟨s,c,z,_,cs,shift,_,_,path,_,rs,_⟩ := residual_prime_root w hi eq k' l' hp pn
  obtain ⟨a,_,_,_,sa,sq,neg,twice,four⟩ := cs
  obtain ⟨d,ad⟩ := grp.reversible.onto a s
  have dd := shift_square w sa sq neg twice four shift ad
  exact ⟨s,a,d,rs,sa,ad,(probe_trace_iff w hi eq k' l' dd).mpr path⟩

/-- A closed witness for the actual readings at the norm-two prime.
    Apply the general zero theorem to the resulting walk. -/
theorem prime_probe_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (i p n s a d : X), Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ Turn Q e o i ∧
      IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧ PrimeEquation Q e o i p ∧
      NormAt Q e o p n ∧ Aligned Q e s ∧ IntrinsicSum Q s a e ∧ IntrinsicSum Q a d s ∧
      ProbeTrace Q e o K L i d p o ∧ (¬ am_star Q e o s s) ∧ Critical Q e o s := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,⟨_,⟨i,hi⟩,law⟩,_⟩ := (prime_probe_return (polar_recover sol ee)).2 e ee
  obtain ⟨line,⟨p,n,ei,two,hp,pn⟩,roots⟩ := law i hi
  obtain ⟨s,a,d,rs,sa,ad,path⟩ := roots p n hp pn
  exact ⟨X,Q,e,o,K,L,i,p,n,s,a,d,ee,origin,pair,hi,ei,two,hp,pn,rs,sa,ad,path,
    line s a d p o rs sa ad path am_refl⟩

#print axioms probe_critical
#print axioms prime_probe_return
#print axioms prime_probe_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

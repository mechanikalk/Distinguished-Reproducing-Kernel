import RHIncidenceLine
import RHWeakDouble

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

variable {B₁ B₂ B₃ : X → X → X → Prop}
variable {ξ η μ ν α β γ δ : X}
variable {T T' : X → X → (X → X → X → Prop) → Prop}

/-- Every finite trace zero has a stationary mode, and every stationary
    mode on a repeated string, visible at its join, gives a trace zero.
    The endpoint is unchanged in each direction. -/
theorem incidence_trace_iff (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) :
    PathTrace Q e o (Gaussian Q e o i) K L z q o ↔
      ∃ T, WeakString Q e o K L i d q T ∧ JoinedMode Q e o T := by
  constructor
  · rintro ⟨u,h,v,g,col,diag⟩
    rcases string_of_columns w hi k' l' dd col with ⟨_,ue,_,vo,ge⟩|⟨T,path,rep⟩
    · subst u v g
      obtain ⟨b,be,ob⟩ := diag
      have same := (rc_add_zero w (am_refl (x:=o))).mp (an_swap w ob)
      exact (ri_two_live w ((ag_rows w same am_refl am_refl).mp be) am_refl).elim
    exact ⟨T,path,(joined_mode_iff w hi k' l' dd path col rep).mpr diag⟩
  rintro ⟨T,path,mode⟩
  obtain ⟨u,h,v,g,col,rep⟩ := columns_of_string w hi k' l' dd path
  exact ⟨u,h,v,g,col,(joined_mode_iff w hi k' l' dd path col rep).mp mode⟩

/-- Allow any representative of the blank trace row. -/
theorem incidence_probe_iff (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rd : Aligned Q e d) :
    (∃ t, ProbeTrace Q e o K L i d q t ∧ SameRow Q t o) ↔
      ∃ T, WeakString Q e o K L i d q T ∧ JoinedMode Q e o T := by
  obtain ⟨z,dd,_⟩ := am_total w rd d
  have eq : ∀ x, Gaussian Q e o i x ↔ Gaussian Q e o i x := fun _ => Iff.rfl
  have same := (probe_trace_iff (a:=q) (t:=o) w hi eq k' l' dd).trans
    (incidence_trace_iff w hi k' l' dd)
  constructor
  · rintro ⟨t,⟨u,h,v,g,walk,ug⟩,zero⟩
    exact same.mp ⟨u,h,v,g,walk,(ag_rows w am_refl am_refl zero).mp ug⟩
  exact fun mode => ⟨o,same.mpr mode,am_refl⟩

/-- The finite comparison theorem and the exact identification with
    the former observable. Its line implication is obtained by testing
    the trial against itself, without the former trace-zero theorem. -/
theorem incidence_trace_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      (∃ i, Turn Q e o i) ∧ ∀ i, Turn Q e o i →
        (∀ d q, Aligned Q e d →
          ((∃ t, ProbeTrace Q e o K L i d q t ∧ SameRow Q t o) ↔
           ∃ T, WeakString Q e o K L i d q T ∧ JoinedMode Q e o T)) ∧
        (∀ s a d q t, Aligned Q e s → IntrinsicSum Q s a e → IntrinsicSum Q a d s →
          ProbeTrace Q e o K L i d q t → SameRow Q t o → Critical Q e o s) ∧
        ∃ p n s a d T, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧
          PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧ Aligned Q e s ∧
          IntrinsicSum Q s a e ∧ IntrinsicSum Q a d s ∧
          WeakString Q e o K L i d p T ∧ JoinedMode Q e o T ∧
          ProbeTrace Q e o K L i d p o ∧ Critical Q e o s
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  refine ⟨turn_exists w,?_⟩
  intro i hi
  refine ⟨fun _ _ => incidence_probe_iff w hi k' l',?_,?_⟩
  · intro s a d q t rs sa ad zero blank
    have rd := az_diff_axis w (az_diff_axis w rs am_unit sa) rs ad
    obtain ⟨T,path,_,_,_,_,_,_,nx,yo,left,right,closed⟩ :=
      (incidence_probe_iff (q:=q) w hi k' l' rd).mp ⟨t,zero,blank⟩
    exact weak_join_line w k' l' rs sa ad path path left right nx yo closed
  obtain ⟨p,n,ei,two,pn,atom⟩ := first_atom w hi
  have hp := (prime_iff_atom w hi).mpr atom
  obtain ⟨s,a,d,T,rs,sa,ad,path,mode⟩ := weak_prime_mode w hi k' l' hp pn
  have rd := az_diff_axis w (az_diff_axis w rs am_unit sa) rs ad
  obtain ⟨t,⟨u,h,v,g,walk,ug⟩,blank⟩ :=
    (incidence_probe_iff (q:=p) w hi k' l' rd).mpr ⟨T,path,mode⟩
  refine ⟨p,n,s,a,d,T,ei,two,hp,pn,rs,sa,ad,path,mode,
    ⟨u,h,v,g,walk,(ag_rows w am_refl am_refl blank).mp ug⟩,?_⟩
  obtain ⟨_,_,_,_,_,_,nx,yo,left,right,closed⟩ := mode
  exact weak_join_line w k' l' rs sa ad path path left right nx yo closed

#print axioms incidence_trace_iff
#print axioms incidence_probe_iff
#print axioms incidence_trace_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

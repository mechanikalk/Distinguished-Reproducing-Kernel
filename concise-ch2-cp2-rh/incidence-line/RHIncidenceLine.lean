import RHWeakLine
import RHWeakCover
import RHPolarSelection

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

/-- One immediate inclusion gives a visible mode. The interior value
    is the unit. Its two adjacent differences are 1 and −p*. -/
theorem weak_prime_mode (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n) :
    ∃ s a d T, Aligned Q e s ∧ IntrinsicSum Q s a e ∧ IntrinsicSum Q a d s ∧
      WeakString Q e o K L i d p T ∧ JoinedMode Q e o T := by
  have eq : ∀ x, Gaussian Q e o i x ↔ Gaussian Q e o i x := fun _ => Iff.rfl
  obtain ⟨r,pr,mul⟩ := pn
  have rp := ad_axis w mul
  have rr := am_star_axis w (am_star_rev w pr)
  have pe := am_one_right w rp
  have cover := (residual_prime_iff w hi eq (unit_one w hi).1 (am_one_live w)).mpr ⟨p,hp,pe⟩
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨b,ne⟩ := grp.reversible.toProbeSum.total n e
  obtain ⟨z,bz,_⟩ := grp.inverse b
  obtain ⟨s,a,d,rs,sa,ad,dd⟩ := first_square w (ro_add w (rr_norm w pr mul) (ro_unit w).1 ne) bz
  have rz := am_closed w dd (ad_axis w dd)
  obtain ⟨j,rj,_⟩ := grp.inverse r
  obtain ⟨c,pj,_⟩ := am_total w rp j
  obtain ⟨v,ez⟩ := grp.reversible.toProbeSum.total e z
  have vc := an_unique w (az_rotate w ne ez bz) (ag_distrib w rj mul pj (am_zero_right w rp))
  have one := weak_edge_read w k' l' dd pr (am_zero_right w rr) (zero e).1
    (am_zero_right w rz) pe (zero p).2
  have two := weak_edge_read w k' l' dd pr (am_one_right w rr) rj
    (am_one_right w rz) pj ((ag_rows w am_refl am_refl vc).mp ez)
  exact ⟨s,a,d,_,rs,sa,ad,weak_start cover pe,e,o,_,_,am_unit,am_null w,am_one_live w,am_refl,
    rfl,rfl,boundary_stationary w (boundary_glue w one two)⟩

/-- From the local return datum alone. Arbitrary finite relations,
    independent intervals, and an explicit mode at every prime.
    This theorem is independent of the entire trace calculation. -/
theorem incidence_line (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      (∀ s, Aligned Q e s → ∃ a d, IntrinsicSum Q s a e ∧ IntrinsicSum Q a d s) ∧
      (∀ s a d, Aligned Q e s → IntrinsicSum Q s a e → IntrinsicSum Q a d s →
        (Critical Q e o s ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
          (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R)) ∧
      (∀ s a d i j p q T T' x y F G, Aligned Q e s → IntrinsicSum Q s a e →
        IntrinsicSum Q a d s → WeakString Q e o K L i d p T → WeakString Q e o K L j d q T' →
        T o x F → T' x y G → ¬ SameRow Q x o → SameRow Q y o →
        StationaryForm Q o (JoinForm Q F G) → Critical Q e o s) ∧
      (∃ i, Turn Q e o i) ∧ ∀ i, Turn Q e o i →
        (∃ p n, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧
          PrimeEquation Q e o i p ∧ NormAt Q e o p n) ∧
        ∀ p n, PrimeEquation Q e o i p → NormAt Q e o p n →
          ∃ s a d T, Aligned Q e s ∧ IntrinsicSum Q s a e ∧ IntrinsicSum Q a d s ∧
            WeakString Q e o K L i d p T ∧ JoinedMode Q e o T ∧ Critical Q e o s
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  refine ⟨?_,?_,?_,turn_exists w,?_⟩
  · intro s _
    obtain ⟨a,sa⟩ := (an_group w).reversible.onto s e
    obtain ⟨d,ad⟩ := (an_group w).reversible.onto a s
    exact ⟨a,d,sa,ad⟩
  · intro s a d rs sa ad
    constructor
    · intro line
      obtain ⟨I,F,r,idx,_,null⟩ := graph_line_witness w k' l' rs sa ad line
      exact ⟨X,I,F,_,idx,null⟩
    rintro ⟨α,I,F,R,idx,null⟩
    exact graph_null_line w k' l' rs sa ad idx null
  · intro s a d i j p q T T' x y F G
    exact weak_join_line w k' l'
  intro i hi
  obtain ⟨p,n,ei,two,pn,atom⟩ := first_atom w hi
  refine ⟨⟨p,n,ei,two,(prime_iff_atom w hi).mpr atom,pn⟩,?_⟩
  intro p n hp pn
  obtain ⟨s,a,d,T,rs,sa,ad,path,mode⟩ := weak_prime_mode w hi k' l' hp pn
  refine ⟨s,a,d,T,rs,sa,ad,path,mode,?_⟩
  obtain ⟨_,_,_,_,_,_,nx,yo,l,r,closed⟩ := mode
  exact weak_join_line w k' l' rs sa ad path path l r nx yo closed

/-- A closed witness with no external scalar field. -/
theorem incidence_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (i p n s a d : X) (T : X → X → (X → X → X → Prop) → Prop), Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ Turn Q e o i ∧
      IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧ PrimeEquation Q e o i p ∧
      NormAt Q e o p n ∧ Aligned Q e s ∧ IntrinsicSum Q s a e ∧ IntrinsicSum Q a d s ∧
      WeakString Q e o K L i d p T ∧ JoinedMode Q e o T ∧ Critical Q e o s := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,⟨_,_,_,⟨i,hi⟩,law⟩,_⟩ := (incidence_line (polar_recover sol ee)).2 e ee
  obtain ⟨⟨p,n,ei,two,hp,pn⟩,roots⟩ := law i hi
  obtain ⟨s,a,d,T,rest⟩ := roots p n hp pn
  exact ⟨X,Q,e,o,K,L,i,p,n,s,a,d,T,ee,origin,pair,hi,ei,two,hp,pn,rest⟩

#print axioms weak_prime_mode
#print axioms incidence_line
#print axioms incidence_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

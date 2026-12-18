import RHGapSharp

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
variable {A B C E F G H I J U V W Y Z : X}

/-- The local return hypothesis of polar_select supplies the entire
    estimate, limit implication and equality examples at every unit
    and for every recovered turn. -/
theorem gap_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      (∃ i, Turn Q e o i) ∧ ∀ i, Turn Q e o i →
        let S := Gaussian Q e o i
        (∀ s, Aligned Q e s →
          ∃ a d j x r, IntrinsicSum Q s a e ∧ IntrinsicSum Q a d s ∧
            am_star Q e o d j ∧ IntrinsicSum Q d j x ∧ am_mul Q e o x x r ∧
            ro_real_square Q e o r ∧ (SameRow Q r o ↔ Critical Q e o s) ∧
            ∀ c z y t l k h, Casimir Q e o s c → IntrinsicSum Q c e z →
              PathTrace Q e o S K L z y t → NormAt Q e o y l → IntrinsicSum Q e l k →
              NormAt Q e o t h →
              ro_positive Q e o l ∧
              ((IntrinsicSum Q e e t ∧ am_mul Q e o k t h) ∨
               ∃ E q, am_mul Q e o k r E ∧ ro_real_square Q e o q ∧ IntrinsicSum Q E q h)) ∧
        (∀ s, Aligned Q e s → TraceApproach Q e o S K L s → TraceDecay Q e o S K L s) ∧
        (∀ s, Aligned Q e s → TraceDecay Q e o S K L s → Critical Q e o s) ∧
        (∀ s, Aligned Q e s → (∀ b, ro_positive Q e o b → ∃ c z y t l k h a, Casimir Q e o s c ∧
            IntrinsicSum Q c e z ∧ PathTrace Q e o S K L z y t ∧ NormAt Q e o y l ∧
            IntrinsicSum Q e l k ∧ NormAt Q e o t h ∧ am_mul Q e o k b a ∧ ro_less Q e o h a) →
          Critical Q e o s) ∧
        (∃ p n, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧
          PrimeEquation Q e o i p ∧ NormAt Q e o p n) ∧
        ∀ p n, PrimeEquation Q e o i p → NormAt Q e o p n →
          (∃ s c z, Casimir Q e o s c ∧ IntrinsicSum Q c e z ∧
            PathTrace Q e o S K L z p o ∧ TraceDecay Q e o S K L s ∧ Critical Q e o s) ∧
          (∃ s a d c z x r t h, IntrinsicSum Q e n z ∧
            IntrinsicSum Q s a e ∧ IntrinsicSum Q a d s ∧ am_star Q e o d d ∧ am_mul Q e o d d z ∧
            Casimir Q e o s c ∧ IntrinsicSum Q c e z ∧ ¬ Critical Q e o s ∧
            IntrinsicSum Q d d x ∧ am_mul Q e o x x r ∧ ro_positive Q e o r ∧
            IntrinsicSum Q z z t ∧ PathTrace Q e o S K L z p t ∧ NormAt Q e o t h ∧
            am_mul Q e o z r h)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices proved : result from ⟨proved,(hs_member_rule sol _).mp proved⟩
  refine ⟨turn_exists w,?_⟩
  intro i hi S
  have eq : ∀ x, S x ↔ Gaussian Q e o i x := fun _ => Iff.rfl
  obtain ⟨p,n,ei,two,pn,atom⟩ := first_atom w hi
  refine ⟨fun _ => gap_bound w hi eq k' l',fun _ => gap_approach w hi eq k' l',
    fun _ => gap_limit w hi eq k' l',fun _ => gap_small w hi eq k' l',
    ⟨p,n,ei,two,(prime_iff_atom w hi).mpr atom,pn⟩,?_⟩
  intro q m hq qm
  obtain ⟨s,c,z,_,cs,shift,_,_,path,near,rs,_⟩ := residual_prime_root w hi eq k' l' hq qm
  have decay := gap_approach w hi eq k' l' rs near
  have fixed := gap_exact w cs shift path am_refl qm
  exact ⟨⟨s,c,z,cs,shift,path,decay,gap_small w hi eq k' l' rs fixed⟩,
    gap_sharp w hi eq k' l' hq qm⟩

/-- The same two tables and prime exhibit both a critical zero and
    a noncritical equality case. No outer inputs are needed. -/
theorem gap_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o i : X) (K L : X → X → X → Prop)
      (p n s c z a b y r t h : X), Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ Turn Q e o i ∧
      IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧ PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧
      Casimir Q e o s c ∧ IntrinsicSum Q c e z ∧ PathTrace Q e o (Gaussian Q e o i) K L z p o ∧
      TraceDecay Q e o (Gaussian Q e o i) K L s ∧ Critical Q e o s ∧
      Casimir Q e o a b ∧ IntrinsicSum Q b e y ∧ IntrinsicSum Q e n y ∧ ¬ Critical Q e o a ∧
      PathTrace Q e o (Gaussian Q e o i) K L y p t ∧ NormAt Q e o t h ∧
      ro_positive Q e o r ∧ am_mul Q e o y r h := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,zero,pair,⟨⟨i,hi⟩,all⟩,_⟩ := (gap_return (polar_recover sol ee)).2 e ee
  obtain ⟨_,_,_,_,⟨p,n,ei,two,hp,pn⟩,roots⟩ := all i hi
  obtain ⟨⟨s,c,z,cs,shift,path,decay,on⟩,
    ⟨a,_,_,b,y,_,r,t,h,en,_,_,_,_,ab,by',off,_,_,pr,_,other,nh,yr⟩⟩ := roots p n hp pn
  exact ⟨X,Q,e,o,i,K,L,p,n,s,c,z,a,b,y,r,t,h,ee,zero,pair,hi,ei,two,hp,pn,
    cs,shift,path,decay,on,ab,by',en,off,other,nh,pr,yr⟩

#print axioms gap_return
#print axioms gap_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

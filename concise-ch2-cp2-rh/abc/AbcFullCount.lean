import AbcAllCeiling

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Use one height threshold across all exponents. The count bound
    may depend on the exponent k and the height cutoff Y. -/
def AbcAllCeilings (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ u, rc_count Q e o u → (¬ SameRow Q u o) →
    ∃ A T J m Z, IntrinsicSum Q e e A ∧ IntrinsicSum Q A e T ∧ IntrinsicSum Q T A J ∧
      IntrinsicSum Q u J m ∧ rc_count Q e o Z ∧ Smaller Q e o e Z ∧
      ∀ Y, rc_count Q e o Y → Smaller Q e o Z Y →
        ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
          ∃ W G H U, rc_count Q e o W ∧ rpow_at Q e o W u G ∧ rpow_at Q e o Y k H ∧
            rpow_at Q e o H m U ∧ Smaller Q e o G U ∧
            AbcAtMost Q e o W (AbcCeilingMass Q e o k Y)

theorem abc_all_ceilings (w : rw_marked Q e o f M D P) : AbcAllCeilings Q e o := by
  intro u hu nu
  obtain ⟨A,T,J,m,Z,two,three,five,uj,hm,hZ,eZ,bound⟩ := abc_first_ceiling w hu nu
  have hA := rc_succ (count_one w) two
  have hJ := count_add w (rc_succ hA three) hA five
  exact ⟨A,T,J,m,Z,two,three,five,uj,hZ,eZ,fun _ hY zy _ =>
    abc_all_ceiling w hu nu hm ⟨J,hJ,uj⟩ hZ eZ bound hY zy⟩

/-- For each fixed k,u the bound on the entire listing satisfies
    W^u < Y^(ku+5). There is no restriction on labels or radicals. -/
def AbcFullCount (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k u, rc_count Q e o k → (¬ SameRow Q k o) → rc_count Q e o u → (¬ SameRow Q u o) →
    ∃ A T J v m Z, IntrinsicSum Q e e A ∧ IntrinsicSum Q A e T ∧ IntrinsicSum Q T A J ∧
      am_mul Q e o k u v ∧ IntrinsicSum Q v J m ∧ rc_count Q e o Z ∧ Smaller Q e o e Z ∧
      ∀ Y, rc_count Q e o Y → Smaller Q e o Z Y →
        ∃ W G U, rc_count Q e o W ∧ rpow_at Q e o W u G ∧ rpow_at Q e o Y m U ∧
          Smaller Q e o G U ∧ AbcAtMost Q e o W (AbcCeilingMass Q e o k Y) ∧
          AbcAtMost Q e o W (AbcMass Q e o k Y)

theorem abc_full_count (w : rw_marked Q e o f M D P) : AbcFullCount Q e o := by
  intro k u hk nk hu nu
  obtain ⟨v,hv,ku⟩ := cd_mul w hk hu
  obtain ⟨A,T,J,m,Z,two,three,five,vJ,hZ,eZ,all⟩ := abc_all_ceilings w v hv (aq_live w ku nk nu)
  refine ⟨A,T,J,v,m,Z,two,three,five,ku,vJ,hZ,eZ,?_⟩
  intro Y hY zy
  obtain ⟨W,G,H,U,hW,wv,yk,hm,GU,cap⟩ := all Y hY zy k hk nk
  obtain ⟨p,_,wu,_⟩ := rpow_total w (cd_axis w hW) hu
  obtain ⟨q,_,ym,_⟩ := rpow_total w (cd_axis w hY) (rpow_count hm)
  have hp := abc_power_count w hW wu
  have hq := abc_power_count w hY ym
  obtain ⟨a,_,pk,_⟩ := rpow_total w (cd_axis w hp) hk
  obtain ⟨b,_,qk,_⟩ := rpow_total w (cd_axis w hq) hk
  have ag := rpow_unique w (abc_power_iterate w wu pk (aq_comm w ku (cd_axis w hu))) wv
  have ub := abc_swap_indices w hk (rpow_count hm) yk ym hm qk
  have pG := rpow_move w pk am_refl am_refl ag
  have qU := rpow_move w qk am_refl am_refl (am_rev ub)
  exact ⟨W,p,q,hW,wu,ym,(abc_order w hq hp).resolve_left
      (fun qp => read_no_back w GU (abc_power_mono w hq hp qp qU pG)),cap,
    abc_fewer cap (fun _ _ _ => abc_mass_ceiling w hY)⟩

#print axioms AbcAllCeilings
#print axioms abc_all_ceilings
#print axioms AbcFullCount
#print axioms abc_full_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

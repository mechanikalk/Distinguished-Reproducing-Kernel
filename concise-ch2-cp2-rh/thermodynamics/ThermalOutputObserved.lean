import ThermalOutputReadback
import ThermalRatioAdjacent
import ThermalObservationOrder

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- A blank row in the collection can never supply a contact.
    Thus adjoining or dropping it preserves the complete shell test. -/
theorem thermal_single_without_empty (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' W' : X → Prop} (cover : ∀ z, W' z ↔ U' z ∨ SameRow Q o z) (q : X) :
    SingleBlank Q e o L W' q ↔ SingleBlank Q e o L U' q := by
  have agree : ∀ z, BlankOn Q e o L W' q z ↔ BlankOn Q e o L U' q z := by
    intro z
    constructor
    · rintro ⟨read,x,wx,hit⟩
      have xz := ((thermal_contact_cell w ee kc lp).2 x z).1.mp hit
      exact ⟨read,x,((cover x).mp wx).resolve_right
        (fun ox => ra_origin w z ((ox z).mpr xz)),hit⟩
    rintro ⟨read,x,ux,hit⟩
    exact ⟨read,x,(cover x).mpr (.inl ux),hit⟩
  constructor
  · rintro ⟨z,hz,only⟩
    exact ⟨z,(agree z).mp hz,fun y hy => only y ((agree y).mpr hy)⟩
  rintro ⟨z,hz,only⟩
  exact ⟨z,(agree z).mpr hz,fun y hy => only y ((agree y).mp hy)⟩

/-- The two direct observations of the cells themselves give
    the same entropy intervals and both ratios as the full history. -/
theorem thermal_output_observed (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    {U' : X → Prop} (run : OutputAfter Q e o K L n U') :
    ∃ i j E' H' x z m p T S A N U V l h y v b q T' S' A' N' U₁ U₂ l' h' a g B t,
      IntrinsicSum Q n e i ∧ IntrinsicSum Q i e j ∧
      (∀ z, E' z ↔ U' z ∨ SameRow Q o z) ∧ (∀ z, H' z ↔ CellOutputs Q e o K L U' z) ∧
      RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h ∧
      RetainedObservation Q e o K L r s k j H' y v b q T' S' A' N' U₁ U₂ l' h' ∧
      IntrinsicSum Q S S a ∧ IntrinsicSum Q S' S' t ∧
      SingleBlank Q e o L U' a ∧ SingleBlank Q e o L (CellOutputs Q e o K L U') t ∧
      SingleBlank Q e o L (PairedOutputs Q e o K L U') t ∧
      hs_cube Q e o a g ∧ am_mul Q e o g g B ∧ am_mul Q e o B T' S' ∧
      EntropyBand Q e o A N l h ∧ EntropyBand Q e o A' N' l' h' ∧ ro_less Q e o h l' ∧
      ro_less Q e o T T' ∧ ro_less Q e o S' S ∧ ro_less Q e o U U₁ ∧ ro_less Q e o V U₂ := by
  obtain ⟨i,Y',ni,first,cover,read⟩ := thermal_output_history w ee kc lp run
  have cn : rc_count Q e o n := run (fun a _ => rc_count Q e o a)
    (fun _ iz => rc_null iz) (fun _ _ _ ci ij => rc_succ ci ij)
  have ci := rc_succ cn ni
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
  obtain ⟨E',x,z,m,p,T,S,A,N,U,V,l,h,one⟩ :=
    thermal_observation_exists w ee kc lp two three five ci (roc_live w cn ni)
  obtain ⟨H',y,v,b,q,T',S',A',N',U₁,U₂,l',h',other⟩ :=
    thermal_observation_exists w ee kc lp two three five (rc_succ ci ij) (roc_live w ci ij)
  have old := fun z => (thermal_retention_unique w one.1 i Y' first am_refl z).trans (cover z)
  have last := fun z => (thermal_retention_unique w other.1 j _ (thermal_retention_step first ij)
    am_refl z).trans (read z)
  obtain ⟨a,g,B,ss,cube,sq,ratio⟩ :=
    (thermal_ratio_adjacent w ee kc lp two three five one other).mp ij
  obtain ⟨a',_,ss0,orig,_⟩ := thermal_observation_single w ee kc lp two three five one
  obtain ⟨t,_,tt,next,_⟩ := thermal_observation_single w ee kc lp two three five other
  have shifted := thermal_single_move (fun z => (last z).symm) next
  have unit := (thermal_output_keep w ee kc lp run).1 e am_refl
  obtain ⟨_,_,_,_,_,_,_,_,_,band⟩ := thermal_observation_read w ee kc lp two three five one
  obtain ⟨_,_,_,_,_,_,_,_,_,band'⟩ := thermal_observation_read w ee kc lp two three five other
  obtain ⟨_,_,_,gap,_,rise,fall,du,dv⟩ :=
    thermal_observation_growth w ee kc lp two three five four nine one other (roc_next w ij)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,only,_⟩ :=
    thermal_blank_stage w ee kc lp two (roc_live w cn ni) one.1
  have start := (only a).mpr (am_trans ((an_group w).single ss ss0) ((only a').mp orig))
  exact ⟨i,j,E',H',x,z,m,p,T,S,A,N,U,V,l,h,y,v,b,q,T',S',A',N',U₁,U₂,l',h',a,g,B,t,ni,ij,old,last,
    one,other,ss,tt,(thermal_single_without_empty w ee kc lp old a).mp start,shifted,
    (thermal_single_without_empty w ee kc lp (thermal_output_contact w ee kc lp unit) t).mp shifted,
    cube,sq,ratio,band,band',gap,rise,fall,du,dv⟩

#print axioms thermal_single_without_empty
#print axioms thermal_output_observed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

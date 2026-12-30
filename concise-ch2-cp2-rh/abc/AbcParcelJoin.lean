import AbcSmoothLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d K L : X}

/-- Append zero or one to the old index. Division by two recovers
    the branch and the old index, even when the two families overlap. -/
theorem abc_parcel_join (w : rw_marked Q e o f M D P) {S T : X → Prop}
    (two : IntrinsicSum Q e e d) (_hK : rc_count Q e o K) (dk : am_mul Q e o d K L)
    (left : AbcSmoothCodes Q e o K S) (right : AbcSmoothCodes Q e o K T) :
    AbcSmoothCodes Q e o L (fun x => S x ∨ T x) := by
  obtain ⟨R,coverR,readR⟩ := left
  obtain ⟨A,coverA,readA⟩ := right
  have he := count_one w
  have hd := rc_succ he two
  have od : Smaller Q e o o d := ⟨d,hd,roc_live w he two,an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩
  have ed : Smaller Q e o e d := ⟨e,he,am_one_live w,two⟩
  refine ⟨fun x i => ∃ u v, CountDivision Q e o d i u v ∧
    ((SameRow Q v o ∧ R x u) ∨ (SameRow Q v e ∧ A x u)),?_,?_⟩
  · intro x hit
    rcases hit with sx|tx
    · obtain ⟨u,hu,uK,xu⟩ := coverR x sx
      obtain ⟨t,ht,du⟩ := cd_mul w hd hu
      have to' : IntrinsicSum Q t o t := (rc_add_zero w am_refl).mpr am_refl
      exact ⟨t,ht,abc_smooth_pack w hu uK (rc_null am_refl) od hd dk du to',
        u,o,⟨hu,rc_null am_refl,od,t,du,to'⟩,.inl ⟨am_refl,xu⟩⟩
    obtain ⟨u,hu,uK,xu⟩ := coverA x tx
    obtain ⟨t,ht,du⟩ := cd_mul w hd hu
    obtain ⟨i,te⟩ := (an_group w).reversible.toProbeSum.total t e
    exact ⟨i,rc_succ ht te,abc_smooth_pack w hu uK he ed hd dk du te,
      u,e,⟨hu,he,ed,t,du,te⟩,.inr ⟨am_refl,xu⟩⟩
  rintro x y i j ⟨u,v,⟨hu,hv,vd,t,du,tv⟩,first⟩ ⟨a,b,⟨ha,hb,bd,s,da,sb⟩,second⟩ ij
  obtain ⟨ua,vb⟩ := abc_smooth_unpack w hu hv vd ha hb bd du tv da sb ij
  rcases first with ⟨vo,xu⟩|⟨ve,xu⟩
  · rcases second with ⟨_,ya⟩|⟨be,_⟩
    · exact readR x y u a xu ya ua
    exact (am_one_live w (am_trans (am_rev be) (am_trans (am_rev vb) vo))).elim
  rcases second with ⟨bo,_⟩|⟨_,ya⟩
  · exact (am_one_live w (am_trans (am_rev ve) (am_trans vb bo))).elim
  exact readA x y u a xu ya ua

/-- An index recovering a factor also recovers its product with one
    fixed multiplier, by agreement of multiplication on rows. -/
theorem abc_parcel_map (w : rw_marked Q e o f M D P) {S : X → Prop}
    (left : AbcSmoothCodes Q e o K S) (D' : X) :
    AbcSmoothCodes Q e o K (fun x => ∃ y, S y ∧ am_mul Q e o D' y x) := by
  obtain ⟨R,cover,read⟩ := left
  refine ⟨fun x i => ∃ y, R y i ∧ am_mul Q e o D' y x,?_,?_⟩
  · rintro x ⟨y,sy,dy⟩
    obtain ⟨i,hi,iK,yi⟩ := cover y sy
    exact ⟨i,hi,iK,y,yi,dy⟩
  rintro x z i j ⟨y,yi,dy⟩ ⟨t,tj,dt⟩ ij
  exact am_congr w dy dt am_refl (read y t i j yi tj ij)

#print axioms abc_parcel_join
#print axioms abc_parcel_map
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

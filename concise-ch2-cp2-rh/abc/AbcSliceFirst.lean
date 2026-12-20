import AbcSliceSavings
import AbcSliceWideCount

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

variable {N : X}

/-- At k=1 the desired square bound holds for ordinary sums at
    every large z. Fix any N before the threshold. The same W covers
    all multipliers whenever z ≤ rad(z)^N. -/
def AbcSliceFirst (Q : X → X → Prop) (e o d N : X) : Prop :=
  ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
    ∀ z, rc_count Q e o z → Smaller Q e o Z z →
      ∃ G W u x v, AbcRadical Q e o z G ∧ rc_count Q e o W ∧ IntrinsicSum Q W e u ∧
        rpow_at Q e o u d x ∧ Smaller Q e o x z ∧ rpow_at Q e o G N v ∧
        AbcAtMost Q e o W (AbcSliceSum Q e o e d z) ∧
        (AbcCap Q e o z N → Within Q e o z v) ∧
        (Within Q e o z v → AbcAtMost Q e o W (AbcOutputSlice Q e o e d z))

theorem abc_slice_first (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hN : rc_count Q e o N)
    (bound : AbcSliceSavings Q e o e d h) (wide : AbcSliceWideCount Q e o e d N) :
    AbcSliceFirst Q e o d N := by
  obtain ⟨A,hA,nA,room⟩ := bound
  obtain ⟨B,hB,_,more⟩ := wide
  obtain ⟨Z,AB⟩ := (an_group w).reversible.toProbeSum.total A B
  have hZ := count_add w hA hB AB
  refine ⟨Z,hZ,abc_add_live w hA hB nA AB,?_⟩
  intro z hz Zz
  have nz : ¬ SameRow Q z o := fun zo =>
    read_no_back w Zz ⟨Z,hZ,an_swap w ((rc_add_zero w zo).mpr am_refl)⟩
  obtain ⟨Az,Bz⟩ := abc_slot_split w hz hA hB AB Zz
  obtain ⟨G,W,u,x,y,rz,hW,wu,ud,ze,xy,sums,_⟩ := room z hz Az
  have nG := ((abc_radical_iff w hz nz).mp rz).2.1
  obtain ⟨v,GN,hv,nv,_⟩ := abc_power w rz.1 nG hN
  have cap : AbcCap Q e o z N → Within Q e o z v :=
    fun c => divisor_within w hz nv ((abc_cap_iff w hz nz rz GN).mp c)
  have lower {t r : X} (te : rpow_at Q e o z e t) (rt : Smaller Q e o r t) :
      Smaller Q e o r z := by
    obtain ⟨b,hb,nb,rb⟩ := rt
    exact ⟨b,hb,nb,(ag_rows w am_refl am_refl (rpow_unique w te (rpow_one w (cd_axis w hz)))).mp rb⟩
  rcases abc_order w hz hv with zv|vz
  · obtain ⟨W',u',x',y',hW',wu',ud',ze',xy',all⟩ := more z G v hz Bz rz GN zv
    exact ⟨G,W',u',x',v,rz,hW',wu',ud',lower ze' xy',GN,
      abc_slice_forget w two hz nz rz (abc_fewer all fun _ _ _ hit => hit.1),cap,fun _ => all⟩
  exact ⟨G,W,u,x,v,rz,hW,wu,ud,lower ze xy,GN,sums,cap,fun zv => (read_no_back w vz zv).elim⟩

#print axioms AbcSliceFirst
#print axioms abc_slice_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

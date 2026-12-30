import AbcSliceBounds
import AbcSliceScales
import AbcSliceTake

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

variable {T : X}

/-- For the whole range of ordinary sums and the stated labels,
    the bound with its successor included has (W+1)^l < z^k. -/
def AbcSliceSavings (Q : X → X → Prop) (e o k l h : X) : Prop :=
  ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
    ∀ z, rc_count Q e o z → Smaller Q e o Z z →
      ∃ G W u x y, AbcRadical Q e o z G ∧ rc_count Q e o W ∧
        IntrinsicSum Q W e u ∧ rpow_at Q e o u l x ∧ rpow_at Q e o z k y ∧
        Smaller Q e o x y ∧ AbcSliceBounds Q e o k l h z G W

theorem abc_slice_savings (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (kl : IntrinsicSum Q k e l)
    (ll : IntrinsicSum Q l l i) (ih : IntrinsicSum Q i e h)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e T) :
    AbcSliceSavings Q e o k l h := by
  have hl := rc_succ hk kl
  have hi := count_add w hl hl ll
  have hh := rc_succ hi ih
  obtain ⟨D',hD,lD⟩ := cd_mul w hl hh
  have nD := aq_live w lD (roc_live w hk kl) (roc_live w hi ih)
  obtain ⟨s,kk⟩ := (an_group w).reversible.toProbeSum.total k k
  obtain ⟨m,p,v,V,hDm,sD,pi',vV,all⟩ :=
    abc_slice_scales w hk kl ll ih two three (count_add w hk hk kk) hD nD
  obtain ⟨J,B,hJ,lJ,kJ,VB⟩ := abc_slice_balance w hk nk kk kl ll ih lD hDm sD pi' vV
  obtain ⟨L,dm,hL,_⟩ := abc_power w (rc_succ (count_one w) two) (roc_live w (count_one w) two)
    (count_mul w hh hD hDm)
  obtain ⟨Z,hZ,nZ,room⟩ := all L hL
  refine ⟨Z,hZ,nZ,?_⟩
  intro z hz Zz
  have nz : ¬ SameRow Q z o := fun zo =>
    read_no_back w Zz ⟨Z,hZ,an_swap w ((rc_add_zero w zo).mpr am_refl)⟩
  obtain ⟨G,W,U,N,Y,rz,hW,nW,Wm,LU,zV,NY,bound⟩ := room z hz Zz
  obtain ⟨u,x,y,wu,ul,zk,xy⟩ := abc_slice_take w two dm hl hk hJ lJ kJ VB hz nz hW nW Wm LU zV NY
  exact ⟨G,W,u,x,y,rz,hW,wu,ul,zk,xy,abc_slice_bounds w hk kk kl ll ih hz nz rz bound⟩

#print axioms AbcSliceSavings
#print axioms abc_slice_savings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import AbcOutputEncode
import AbcOutputCeiling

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

variable {B C D' F H K L V W Y : X}

/-- The second word recovers the first, and the first recovers the
    label. Different labels for the same two summands count separately. -/
theorem abc_output_decode (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (hW : rc_count Q e o W)
    (all : ∀ a b j, AbcOutputEntry Q e o k l Y a b j →
      ∃ i, rc_count Q e o i ∧ Smaller Q e o i W ∧
        ∃ r, AbcWord Q e o B m a j r ∧ AbcWord Q e o B m b r i) :
    AbcAtMost Q e o W (AbcOutputEntry Q e o k l Y) := by
  refine abc_slope_list w (R := fun a b j i =>
    ∃ r, AbcWord Q e o B m a j r ∧ AbcWord Q e o B m b r i) hW all ?_
  intro a b j x y u i t _ _ _ first second same
  obtain ⟨ju,ax,by'⟩ := abc_label_pair w hB first second same
  exact ⟨ax,by',ju⟩

theorem abc_output_forget (w : rw_marked Q e o f M D P)
    (bound : AbcAtMost Q e o W (AbcOutputEntry Q e o k l Y)) :
    AbcAtMost Q e o W (AbcOutputFailure Q e o k l Y) := by
  intro n T hn all sep
  refine bound n (fun i a b _ => ∃ c, T i a b c ∧ AbcOutputFailure Q e o k l Y a b c) hn ?_ ?_
  · intro i hi hin
    obtain ⟨a,b,c,ti,hit⟩ := all i hi hin
    exact ⟨a,b,e,⟨c,ti,hit⟩,abc_output_unit w hit⟩
  rintro i j a b _ x y _ ⟨c,ti,_,_,_,_,_,point,_⟩ ⟨z,tj,_,_,_,_,_,other,_⟩ ax by' _
  exact sep i j a b c x y z ti tj ax by' (abc_point_unique w point other ax by').1

/-- For each prescribed L, all sufficiently large output ceilings
    have a common listing bound W with L W^m < Y^V. -/
def AbcOutputCount (Q : X → X → Prop) (e o k l m V : X) : Prop :=
  ∀ L, rc_count Q e o L → ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
    ∀ Y, rc_count Q e o Y → Smaller Q e o Z Y →
      ∃ W U T P, rc_count Q e o W ∧ (¬ SameRow Q W o) ∧
        rpow_at Q e o W m U ∧ am_mul Q e o L U T ∧ rpow_at Q e o Y V P ∧
        Smaller Q e o T P ∧ AbcAtMost Q e o W (AbcOutputEntry Q e o k l Y) ∧
        AbcAtMost Q e o W (AbcOutputFailure Q e o k l Y)

theorem abc_output_count (w : rw_marked Q e o f M D P)
    (kl : IntrinsicSum Q k e l) (two : IntrinsicSum Q e e b)
    (hD : rc_count Q e o D') (dD : Within Q e o b D')
    (lD : am_mul Q e o l D' m) (kD : am_mul Q e o k D' p) (pd : IntrinsicSum Q p b v)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (hv : rc_count Q e o v)
    (vV : IntrinsicSum Q v e V) : AbcOutputCount Q e o k l m V := by
  obtain ⟨K,d,q,F,H,widths,hK,hd,hq,Km,qV,FH⟩ := abc_output_widths w hm nm hv vV
  intro L hL
  obtain ⟨Z,hZ,nZ,room⟩ := abc_output_ceiling w two hd hK hm hq (rc_succ hv vV)
    (roc_live w hv vV) Km qV FH hL
  refine ⟨Z,hZ,nZ,?_⟩
  intro Y hY ZY
  obtain ⟨B,C,W,U,T,P',hB,eB,dB,Bq,YC,BK,hW,nW,Wm,LU,YP,TP⟩ := room Y hY ZY
  have bound : AbcAtMost Q e o W (AbcOutputEntry Q e o k l Y) :=
    abc_output_decode w hB hW (m := m) (fun _ _ _ =>
      abc_output_encode w kl two hD dD lD kD pd hm nm hY widths hB eB dB Bq YC BK)
  exact ⟨W,U,T,P',hW,nW,Wm,LU,YP,TP,bound,abc_output_forget w bound⟩

#print axioms abc_output_decode
#print axioms abc_output_forget
#print axioms AbcOutputCount
#print axioms abc_output_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

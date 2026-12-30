import AbcParcelCut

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

variable {H J F T : X}

/-- The quotient in s = HJ+r gives one common cutoff J.
    For every fixed m it eventually satisfies s^m < J^(m+1). -/
theorem abc_parcel_limit (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hF : rc_count Q e o F) (nF : ¬ SameRow Q F o)
    (hm : rc_count Q e o m) (ml : IntrinsicSum Q m e l) :
    ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
      ∀ s r t H J v, rc_count Q e o s → (¬ SameRow Q s o) → Smaller Q e o T s →
        AbcRadical Q e o s r → CountLength Q e o r t → rpow_at Q e o F t H →
        CountDivision Q e o H s J v →
        (¬ SameRow Q J o) ∧ ∀ x z, rpow_at Q e o s m x → rpow_at Q e o J l z → Smaller Q e o x z := by
  have hl := rc_succ hm ml
  obtain ⟨T,hT,nT,price⟩ := abc_parcel_price w two hF nF hl
  refine ⟨T,hT,nT,?_⟩
  intro s r t H J v hs ns Ts rad len Ft div
  have hH := abc_power_count w hF Ft
  have nH := abc_power_live w hF nF Ft
  obtain ⟨q,hq,Hd⟩ := cd_mul w hH (rc_succ (count_one w) two)
  obtain ⟨y,ql,_⟩ := abc_power w hq (aq_live w Hd nH (roc_live w (count_one w) two)) hl
  have ys := price s r t H q y hs ns Ts rad len Ft Hd ql
  obtain ⟨x,sm,_⟩ := abc_power w hs ns hm
  exact ⟨(abc_parcel_cut w two hs ns hH nH ml Hd ql ys sm div).1,
    fun _ _ sy Jz => (abc_parcel_cut w two hs ns hH nH ml Hd ql ys sy div).2 _ Jz⟩

/-- The linear bound through J works even below the threshold.
    If the quotient is zero this part of the listing is empty. -/
theorem abc_parcel_small (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (ss : am_mul Q e o s s u)
    (hH : rc_count Q e o H) (table : AbcParcelTable Q e o s s u H)
    (div : CountDivision Q e o H s J v) (hk : rc_count Q e o k)
    (nk : ¬ SameRow Q k o) (kl : IntrinsicSum Q k e l) :
    AbcAtMost Q e o s (fun a b j => AbcSmoothEntry Q e o s k l a b j ∧ Within Q e o j J) := by
  obtain ⟨hJ,hv,_,g,HJ,gv⟩ := div
  refine abc_parcel_list w hH hs table ?_
  rintro a b j ⟨hit,jJ⟩
  obtain ⟨ab,hj,nj,_⟩ := abc_parcel_entry w hk nk kl hs ns ss hit
  obtain ⟨x,_,Hj⟩ := cd_mul w hH hj
  exact ⟨ab,hj,nj,x,Hj,within_trans w
    (abc_mul_mono w hH hJ (abc_within_self w H) jJ Hj HJ) ⟨v,hv,gv⟩⟩

#print axioms abc_parcel_limit
#print axioms abc_parcel_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

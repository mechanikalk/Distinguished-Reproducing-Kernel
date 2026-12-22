import AbcQuietPool
import AbcQuietSide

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

variable {B C H R T U V W : X}

/-- Enlarge the set of codes without changing what any code reads. -/
theorem abc_quiet_widen (w : rw_marked Q e o f M D P) {S : X → Prop}
    (hV : rc_count Q e o V) (UV : Within Q e o U V)
    (small : AbcSmoothCodes Q e o U S) : AbcSmoothCodes Q e o V S := by
  obtain ⟨A,cover,read⟩ := small
  refine ⟨A,?_,read⟩
  intro x hit
  obtain ⟨i,hi,iU,xi⟩ := cover x hit
  exact ⟨i,hi,(abc_order w hV hi).resolve_left
    (fun Vi => read_no_back w iU (within_trans w UV Vi)),xi⟩

/-- The same support test codes either a height or both summands.
    In the second case the recovered sum determines the height. -/
theorem abc_quiet_pair (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (nB : ¬ SameRow Q B o)
    (BB : am_mul Q e o B B C) (CC : IntrinsicSum Q C C W)
    (codes : AbcSmoothCodes Q e o B (fun x => AbcSmooth Q e o a x ∧ Within Q e o x H)) :
    AbcSmoothCodes Q e o W (fun c =>
      (AbcSmooth Q e o a c ∧ Within Q e o c H) ∨ ∃ i j,
        AbcSmooth Q e o a i ∧ AbcSmooth Q e o a j ∧ IntrinsicSum Q i j c ∧ Within Q e o c H) := by
  have hC := count_mul w hB hB BB
  have BC := divisor_within w hB (aq_live w BB nB nB) ⟨B,hB,BB⟩
  refine abc_quiet_union w hC hC CC (abc_quiet_widen w hC BC codes) ?_
  obtain ⟨A,cover,read⟩ := codes
  refine ⟨fun c x => ∃ i j u v t, IntrinsicSum Q i j c ∧ A i u ∧ A j v ∧
    rc_count Q e o u ∧ rc_count Q e o v ∧ Smaller Q e o v B ∧
    am_mul Q e o B u t ∧ IntrinsicSum Q t v x,?_,?_⟩
  · rintro c ⟨i,j,si,sj,ij,cH⟩
    have iH := within_trans w (show Within Q e o i c from ⟨j,sj.1,ij⟩) cH
    have jH := within_trans w (show Within Q e o j c from ⟨i,si.1,an_swap w ij⟩) cH
    obtain ⟨u,hu,uB,iu⟩ := cover i ⟨si,iH⟩
    obtain ⟨v,hv,vB,jv⟩ := cover j ⟨sj,jH⟩
    obtain ⟨t,ht,Bu⟩ := cd_mul w hB hu
    obtain ⟨x,tv⟩ := (an_group w).reversible.toProbeSum.total t v
    exact ⟨x,count_add w ht hv tv,abc_smooth_pack w hu uB hv vB hB BB Bu tv,
      i,j,u,v,t,ij,iu,jv,hu,hv,vB,Bu,tv⟩
  rintro c d x y ⟨i,j,u,v,t,ij,iu,jv,hu,hv,vB,Bu,tv⟩
    ⟨l,m,r,s,z,lm,lr,ms,hr,hs,sB,Br,zs⟩ xy
  obtain ⟨ur,vs⟩ := abc_smooth_unpack w hu hv vB hr hs sB Bu tv Br zs xy
  exact (an_group w).single ((ag_rows w (read i l u r iu lr ur)
    (read j m v s jv ms vs) am_refl).mp ij) lm

/-- The threshold for coding one support is independent of that
    support. Pool all positive supports through s in one relation. -/
theorem abc_quiet_codes (w : rw_marked Q e o f M D P)
    (kl : IntrinsicSum Q k e l) (hH : rc_count Q e o H)
    (hs : rc_count Q e o s) (sH : Within Q e o s H)
    (ss : am_mul Q e o s s z) (zl : rpow_at Q e o z l u) (Hk : rpow_at Q e o H k u)
    (hB : rc_count Q e o B) (nB : ¬ SameRow Q B o)
    (BB : am_mul Q e o B B C) (CC : IntrinsicSum Q C C W) (Ws : am_mul Q e o W s U)
    (each : ∀ a, rc_count Q e o a → (¬ SameRow Q a o) → Within Q e o a H →
      AbcSmoothCodes Q e o B (fun x => AbcSmooth Q e o a x ∧ Within Q e o x H)) :
    AbcSmoothCodes Q e o U (fun c => AbcEarlyHeight Q e o k c ∧ Within Q e o c H) := by
  let T := fun a c => (AbcSmooth Q e o a c ∧ Within Q e o c H) ∨ ∃ i j,
    AbcSmooth Q e o a i ∧ AbcSmooth Q e o a j ∧ IntrinsicSum Q i j c ∧ Within Q e o c H
  have move : ∀ a b c, SameRow Q a b → T a c → T b c := by
    intro a b c ab
    have shift {i : X} (h : AbcSmooth Q e o a i) : AbcSmooth Q e o b i :=
      ⟨h.1,h.2.1,fun p hp pi => cd_move w (h.2.2 p hp pi) am_refl ab⟩
    rintro (⟨hit,cH⟩|⟨i,j,si,sj,ij,cH⟩)
    · exact .inl ⟨shift hit,cH⟩
    exact .inr ⟨i,j,shift si,shift sj,ij,cH⟩
  have hC := count_mul w hB hB BB
  obtain ⟨A,cover,read⟩ := abc_quiet_pool w T move (count_add w hC hC CC) hs Ws
    (fun a ha na as' => abc_quiet_pair w hB nB BB CC (each a ha na (within_trans w as' sH)))
  refine ⟨A,?_,read⟩
  rintro c ⟨pick,cH⟩
  obtain ⟨a,ha,na,as',side⟩ := abc_quiet_side w kl pick cH hH hs ss zl Hk (abc_within_self w u)
  refine cover c ⟨a,ha,na,as',?_⟩
  rcases side with hit|⟨i,j,si,sj,ij⟩
  · exact .inl ⟨hit,cH⟩
  exact .inr ⟨i,j,si,sj,ij,cH⟩

#print axioms abc_quiet_widen
#print axioms abc_quiet_pair
#print axioms abc_quiet_codes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

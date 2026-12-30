import AbcFoldSend
import AbcFoldMinimum
import AbcFoldLower
import AbcFoldTail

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

variable {H B I J F T : X}

theorem abc_fold_back (w : rw_marked Q e o f M D P)
    (hH : rc_count Q e o H) (cut : AbcFoldPrefix Q e o H B)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (per : AbcFoldPeriod Q e o H t)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (cost : AbcFoldCost Q e o t d k j F) (hI : rc_count Q e o I) (nI : ¬ SameRow Q I o)
    (IF : am_mul Q e o I F J) (bound : AbcFoldAt Q e o H d j I) :
    ∀ a b c n r, AbcPoint Q e o a b c n r → AbcEstimate Q e o c r k J := by
  intro a b c n r point
  obtain ⟨x,y,z,m,s,im,lower⟩ := abc_fold_send w ht nt per hd nd point
  exact lower k j F I J cost hI nI IF
    (abc_fold_restore w hH cut im.1 (abc_fold_read w im).1 hI bound)

theorem abc_fold_iff (w : rw_marked Q e o f M D P)
    (hH : rc_count Q e o H) (base : AbcFoldBase Q e o H B) (cut : AbcFoldPrefix Q e o H B)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (per : AbcFoldPeriod Q e o H t)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    AbcUniform Q e o ↔ AbcFoldQuestion Q e o H d := by
  constructor
  · intro all k hk nk
    obtain ⟨I,hI,nI,bound⟩ := abc_fold_forward w hH base cut all hk nk
    exact ⟨I,hI,nI,bound d⟩
  intro all k hk nk
  obtain ⟨j,F,hj,nj,hF,nF,cost⟩ := abc_fold_cost w ht nt hd nd hk nk
  obtain ⟨I,hI,nI,bound⟩ := all j hj nj
  obtain ⟨J,hJ,IF⟩ := cd_mul w hI hF
  have descend := abc_fold_back w hH cut ht nt per hd nd cost hI nI IF bound
  exact ⟨J,hJ,aq_live w IF nI nF,fun a b c n r x y z point => descend a b c n r point x y z⟩

/-- One test index per chosen degree, with unbounded degrees. -/
def AbcFoldDiagonal (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ d H t j F T, rc_count Q e o d ∧ (¬ SameRow Q d o) ∧ Within Q e o k d ∧
      am_mul Q e o d d H ∧ rc_count Q e o t ∧ (¬ SameRow Q t o) ∧
      AbcFoldPeriod Q e o H t ∧
      (∀ i, rc_count Q e o i → (AbcFoldPeriod Q e o H i ↔ CountDvd Q e o t i)) ∧
      rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ rc_count Q e o F ∧ (¬ SameRow Q F o) ∧
      AbcFoldCost Q e o t d d j F ∧ rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
      AbcFoldTail Q e o H d j T

theorem abc_fold_diagonal (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ AbcFoldDiagonal Q e o := by
  constructor
  · intro all k hk nk
    obtain ⟨H,hH,kk⟩ := cd_mul w hk hk
    obtain ⟨B,base,cut,_⟩ := abc_fold_base w hH
    obtain ⟨t,ht,nt,per,first⟩ := abc_fold_minimum w hH
    obtain ⟨j,F,hj,nj,hF,nF,cost⟩ := abc_fold_cost w ht nt hk nk hk nk
    obtain ⟨T,hT,nT,tail⟩ := abc_fold_tail w hH base cut all hj
    exact ⟨k,H,t,j,F,T,hk,nk,abc_within_self w k,kk,ht,nt,per,first,hj,nj,hF,nF,
      cost,hT,nT,tail k⟩
  intro all k hk nk
  obtain ⟨d,H,t,j,F,T,hd,nd,kd,dd,ht,nt,per,_,hj,_,hF,nF,cost,hT,nT,tail⟩ := all k hk nk
  have hH := count_mul w hd hd dd
  obtain ⟨B,_,cut,_⟩ := abc_fold_base w hH
  obtain ⟨I,Tj,hI,nI,_⟩ := abc_power w hT nT hj
  have bound := abc_fold_tail_bound w hH cut hT nT Tj tail
  obtain ⟨J,hJ,IF⟩ := cd_mul w hI hF
  have nJ := aq_live w IF nI nF
  have descend := abc_fold_back w hH cut ht nt per hd nd cost hI nI IF bound
  refine ⟨J,hJ,nJ,?_⟩
  intro a b c n r x y z point
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  exact abc_fold_lower w hc nc hr nr hJ nJ kd (descend a b c n r point) x y z

#print axioms abc_fold_back
#print axioms abc_fold_iff
#print axioms AbcFoldDiagonal
#print axioms abc_fold_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import AbcFoldExact
import AbcFoldTransfer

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

variable {H I B : X}

/-- A restricted question expressed without the full radical. -/
def AbcFoldTrial (Q : X → X → Prop) (e o H d x y z m t : X) : Prop :=
  rc_count Q e o x ∧ rc_count Q e o y ∧ (¬ SameRow Q x o) ∧ (¬ SameRow Q y o) ∧
  CountCoprime Q e o x y ∧ IntrinsicSum Q x y z ∧
  (∃ u, am_mul Q e o x y u ∧ am_mul Q e o u z m) ∧
  AbcFoldPair Q e o H d x z ∧ AbcFoldRough Q e o H m t

def AbcFoldAt (Q : X → X → Prop) (e o H d k I : X) : Prop :=
  ∀ x y z m t, AbcFoldTrial Q e o H d x y z m t → AbcEstimate Q e o z t k I

def AbcFoldQuestion (Q : X → X → Prop) (e o H d : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ I, rc_count Q e o I ∧ (¬ SameRow Q I o) ∧ AbcFoldAt Q e o H d k I

theorem abc_fold_trial (w : rw_marked Q e o f M D P)
    (trial : AbcFoldTrial Q e o H d x y z m t) :
    ∃ s, AbcPoint Q e o x y z m s := by
  obtain ⟨hx,hy,nx,ny,cop,xy,⟨u,prod,uz⟩,_⟩ := trial
  have hm := count_mul w (count_mul w hx hy prod) (count_add w hx hy xy) uz
  have nm := aq_live w uz (aq_live w prod nx ny) (abc_add_live w hx hy nx xy)
  obtain ⟨s,rad⟩ := abc_radical_exists w hm nm
  exact ⟨s,hx,hy,nx,ny,cop,xy,⟨u,prod,uz⟩,rad⟩

/-- The forward coefficient works for every degree at once. The
    small-prime factor depends on the cutoff alone. -/
theorem abc_fold_forward (w : rw_marked Q e o f M D P)
    (hH : rc_count Q e o H) (base : AbcFoldBase Q e o H B) (cut : AbcFoldPrefix Q e o H B)
    (all : AbcUniform Q e o) (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ I, rc_count Q e o I ∧ (¬ SameRow Q I o) ∧ ∀ d, AbcFoldAt Q e o H d k I := by
  obtain ⟨a,ha,na,bound⟩ := all k hk nk
  obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨v,Bl,hv,nv,_⟩ := abc_power w cut.1 cut.2.1 (rc_succ hk kl)
  obtain ⟨I,hI,av⟩ := cd_mul w ha hv
  refine ⟨I,hI,aq_live w av na nv,?_⟩
  intro d x y z m t trial
  obtain ⟨s,point⟩ := abc_fold_trial w trial
  obtain ⟨_,_,_,_,_,_,_,pair,rough⟩ := trial
  have Bt := abc_fold_exact w hH base cut point pair rough
  exact abc_estimate_scale w cut.1 rough.1 ha kl Bt Bl av (fun p q g => bound x y z m s p q g point)

/-- Recover the ordinary reading at the tested point. No factor is
    needed in this direction because t divides s. -/
theorem abc_fold_restore (w : rw_marked Q e o f M D P)
    (hH : rc_count Q e o H) (cut : AbcFoldPrefix Q e o H B)
    (point : AbcPoint Q e o x y z m s) (pair : AbcFoldPair Q e o H d x z)
    (hI : rc_count Q e o I) (bound : AbcFoldAt Q e o H d k I) :
    AbcEstimate Q e o z s k I := by
  obtain ⟨_,_,hm,nm,hs,ns,_⟩ := abc_positive w point
  obtain ⟨hx,hy,nx,ny,cop,xy,prod,rad⟩ := point
  obtain ⟨t,rough,_,ts,_⟩ := abc_fold_rough w hH cut hm nm rad
  exact abc_fold_enlarge w rough.1 hs (divisor_within w rough.1 ns ts) hI (abc_within_self w I)
    (bound x y z m t ⟨hx,hy,nx,ny,cop,xy,prod,pair,rough⟩)

#print axioms AbcFoldTrial
#print axioms AbcFoldAt
#print axioms AbcFoldQuestion
#print axioms abc_fold_trial
#print axioms abc_fold_forward
#print axioms abc_fold_restore
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

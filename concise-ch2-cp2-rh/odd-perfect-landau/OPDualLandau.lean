import OPDualTest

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

variable {K L : X → X → X → Prop} {A B : X → X → Prop}

/-- A common test row packs all earlier possibilities into one
    incidence question. There is no bound in the image statement. -/
theorem op_dual_landau (w : rw_marked Q e o f M D P)
    (kr : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lr : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (hi : Turn Q e o i) :
    (∀ z, rc_count Q e o z → (¬ SameRow Q z o) →
      ∃ x p A B, rc_count Q e o x ∧ pmv_pair Q A B ∧ A e p ∧
        OPCompactMark Q K x p A ∧ OPPartnerMark Q e o L x A ∧
        ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) ∧
        ¬ RowMoved Q (rc_count Q e o) A z) ↔
    (∀ m, rc_count Q e o m → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) := by
  constructor
  · intro separate m hm
    obtain ⟨c,hc,mm⟩ := cd_mul w hm hm
    obtain ⟨k,ce⟩ := (an_group w).reversible.toProbeSum.total c e
    obtain ⟨z,hz,nz,all⟩ := count_common_multiple w (rc_succ hc ce)
    obtain ⟨x,p,A,B,hx,pair,ep,compact,_,imm,miss⟩ := separate z hz nz
    have hp := (count_prime_motion w).mpr ⟨A,B,pair,ep,imm⟩
    have ret := (op_dual_test w kr lr hi x p A B hx hp.1 pair ep).1.mp compact
    obtain ⟨a,_,xx⟩ := cd_mul w hx hx
    obtain ⟨n,ae⟩ := (an_group w).reversible.toProbeSum.total a e
    have ap := (ag_rows w am_refl am_refl ((op_column_return w hi hx xx ae p).mp ret)).mp ae
    refine ⟨x,a,p,hx,(op_bound w hx hm).resolve_left ?_,xx,ap,hp⟩
    intro xm
    have pk := (op_shift w (an_swap w ap) (an_swap w ce)).mpr (op_mul_limits w hm hx xm xm xx mm)
    exact miss ((count_image_action w pair ep z).mpr (all p hp.1 hp.2.1 pk))
  intro many z hz nz
  obtain ⟨x,a,n,hx,zx,xx,ae,hn⟩ := many z hz
  obtain ⟨A,B,pair,en,imm⟩ := (count_prime_motion w).mp hn
  obtain ⟨compact,partner⟩ := op_dual_test w kr lr hi x n A B hx hn.1 pair en
  have ret := (op_column_return w hi hx xx ae n).mpr am_refl
  refine ⟨x,n,A,B,hx,pair,en,compact.mpr ret,partner.mpr ret,imm,?_⟩
  intro moved
  obtain ⟨g,hg,_,xg⟩ := pairing_below w ae (count_square_bound w hx xx)
  exact read_no_back w zx (within_trans w ⟨g,hg,xg⟩
    (divisor_within w hn.1 nz ((count_image_action w pair en z).mp moved)))

#print axioms op_dual_landau
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

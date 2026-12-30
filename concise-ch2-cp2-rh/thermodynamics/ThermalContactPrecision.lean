import ThermalRetainedContact
import ThermalContactFit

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

/-- Every positive count tolerance is attained for the two readings
    together after at most 5g+1 evaluations. Both remain positive at
    every such finite stage. The starting count is a sufficient one. -/
theorem thermal_contact_precision (w : rw_marked Q e o f M D P)
    (ee : Q e e) (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k) :
    ∀ g, rc_count Q e o g → ¬ SameRow Q g o →
      ∃ B n, am_mul Q e o g k B ∧ IntrinsicSum Q B e n ∧
        rc_count Q e o n ∧ ¬ SameRow Q n o ∧
        ∀ j, rc_count Q e o j → RadialLe Q e o n j →
          ∃ V' d m u p S x W i l A G N H F z C D' E,
            RetentionAfter Q e o K L (SameRow Q o) j V' ∧ RadiusPeak Q e o V' d m ∧
            NearestContact Q e o V' u p ∧ Q d u ∧ L d u o ∧
            PeakRatio Q e o K L r s p S ∧ ro_positive Q e o S ∧
            ModeGeometry Q e o K L r s S x W i l A G N ∧ SameRow Q i p ∧
            IntrinsicSum Q e H N ∧ am_mul Q e o r A F ∧ IntrinsicSum Q F H z ∧
            am_mul Q e o m z k ∧ am_mul Q e o g A C ∧ am_mul Q e o g H D' ∧
            am_mul Q e o g z E ∧ ro_positive Q e o C ∧ ro_less Q e o C D' ∧
            ro_less Q e o D' E ∧ ro_less Q e o E e := by
  intro g cg ng
  have cr := rc_succ (count_one w) two
  have ck := count_add w cr (rc_succ cr three) five
  obtain ⟨B,gk,_⟩ := am_total w (am_star_axis w (rc_self w cg)) k
  have cb := count_mul w cg ck gk
  obtain ⟨n,bn⟩ := (an_group w).reversible.toProbeSum.total B e
  have pn := ro_rise w (roc_nonnegative w cb) (ro_unit w) bn
  refine ⟨B,n,gk,bn,rc_succ cb bn,pn.2,?_⟩
  intro j cj le
  have nz := ((ro_pos_iff w).mpr (thermal_strict_weak w ((ro_pos_iff w).mp pn) le)).2
  obtain ⟨V',run⟩ := thermal_retention_exists K L (SameRow Q o) cj
  obtain ⟨_,d,m,u,p,cm,nm,jm,_,top,_,_,_,_,_,_,mp,_,hit,blank,least,_⟩ :=
    thermal_retained_contact w ee k' l' nz run
  obtain ⟨_,_,_,S,_,_,x,W,i,l,A,G,N,H,F,z,_,_,_,_,_,_,best,_,ps,_,_,_,_,_,
    geo,ip,_,_,en,rf,fh,mz,_,gain⟩ := thermal_contact_fit w k' l' two three five cm nm mp
  obtain ⟨C,D',E,b',ga,gh,gz,gk',pc,cd,de,test,_⟩ := gain g ⟨roc_nonnegative w cg,ng⟩
  have bm := thermal_strict_weak w (roc_next w bn) (thermal_le_trans w le jm)
  have lt := test.mpr (ro_lt_rows w bm (am_congr w gk gk' am_refl am_refl) am_refl)
  exact ⟨V',d,m,u,p,S,x,W,i,l,A,G,N,H,F,z,C,D',E,run,top,least,hit,blank,
    best,ps,geo,ip,en,rf,fh,mz,ga,gh,gz,pc,cd,de,lt⟩

#print axioms thermal_contact_precision
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

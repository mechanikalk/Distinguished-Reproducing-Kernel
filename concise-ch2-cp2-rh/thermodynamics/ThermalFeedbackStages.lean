import ThermalCoupledStages
import ThermalLabelsFixed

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

/-- Testing an earlier contact against a different retained row
    distinguishes it, even arbitrarily far into the iteration. -/
theorem thermal_contact_memory (w : rw_marked Q e o f M D P)
    (ee : Q e e) (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (sol : rax_solution Q e K L) (rx : ReachedRows Q e o K L x) (xz : Q x z) :
    ∀ y, ReachedRows Q e o K L y → (L y z o ↔ SameRow Q y x) := by
  obtain ⟨_,axis,_,_,labels,_⟩ := thermal_labels_fixed w k' l' sol
  intro y ry
  exact (((thermal_contact_cell w ee k' l').2 y z).1).trans
    (ac_level w (axis y (labels y ry)) (axis x (labels x rx)) xz).symm

/-- Every positive continuation separates the ratios and entropy
    intervals, even though both contact pairs return identical
    labels. Exchanging their second inputs removes both blanks. -/
theorem thermal_feedback_stages (w : rw_marked Q e o f M D P)
    (ee : Q e e) (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (sol : rax_solution Q e K L)
    (cell : ∀ x y, Q x y ↔ K x y h ∧ L x y o)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (ci : rc_count Q e o i) (ni : ¬ SameRow Q i o) :
    ∃ E' x m z p T S F G a b A N U V j l,
      RetentionAfter Q e o K L (SameRow Q o) i E' ∧
      RadiusPeak Q e o E' x m ∧ NearestContact Q e o E' z p ∧
      K x z h ∧ L x z o ∧ (∀ y, ReachedRows Q e o K L y → (L y z o ↔ SameRow Q y x)) ∧
      PeakRatio Q e o K L r s m T ∧ PeakRatio Q e o K L r s p S ∧
      CoupledModes Q e o K L r s m p T S F G a b A N U V ∧ EntropyBand Q e o A N l j ∧
      ∀ g, rc_count Q e o g → ¬ SameRow Q g o →
        ∃ f' H' y n z' v T' S' F' G' a' b' A' N' U' V' j' l',
          IntrinsicSum Q i g f' ∧ RetentionAfter Q e o K L E' g H' ∧
          RetentionAfter Q e o K L (SameRow Q o) f' H' ∧
          RadiusPeak Q e o H' y n ∧ NearestContact Q e o H' z' v ∧
          K y z' h ∧ L y z' o ∧ ¬ L x z' o ∧ ¬ L y z o ∧
          (∀ q, ReachedRows Q e o K L q → (L q z' o ↔ SameRow Q q y)) ∧
          PeakRatio Q e o K L r s n T' ∧ PeakRatio Q e o K L r s v S' ∧
          CoupledModes Q e o K L r s n v T' S' F' G' a' b' A' N' U' V' ∧
          EntropyBand Q e o A' N' l' j' ∧ ro_less Q e o j l' ∧
          ro_less Q e o T T' ∧ ro_less Q e o S' S ∧ ro_less Q e o U U' := by
  obtain ⟨k,five⟩ := (an_group w).reversible.toProbeSum.total r s
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  obtain ⟨c,four,_⟩ := am_total w (am_star_axis w (ro_self w pr.1)) r
  obtain ⟨d,nine,_⟩ := am_total w (am_star_axis w (ro_self w ps.1)) s
  obtain ⟨E',x,m,z,p,run,top,near,xz,_,_,_,
    T,S,t,u,F,G,a,b,A,N,U,V,_,l,j,outer,inner,_,_,_,_,_,pair,_,_,_,_,band,step⟩ :=
    thermal_coupled_stages w ee k' l' two three five four nine ci ni
  have rx : ReachedRows Q e o K L x := ⟨i,E',run,top.1⟩
  have past := thermal_contact_memory w ee k' l' sol rx xz
  have old := (cell x z).mp xz
  refine ⟨E',x,m,z,p,T,S,F,G,a,b,A,N,U,V,j,l,run,top,near,old.1,old.2,past,
    outer,inner,pair,band,?_⟩
  intro g cg ng
  obtain ⟨f',H',y,n,z',v,add,next,after,_,high,least,yz,_,_,mn,_,
    T',S',_,_,F',G',a',b',A',N',U',V',_,l₁,j',out',in',_,_,_,_,_,later,
    _,_,_,_,band',_,_,gap,_,_,_,_,_,_,_,⟨q,pq,tq,sq⟩,_,_,⟨u',pu,uu,_⟩⟩ := step g cg ng
  have ry : ReachedRows Q e o K L y := ⟨f',H',after,high.1⟩
  have future := thermal_contact_memory w ee k' l' sol ry yz
  have fresh := (cell y z').mp yz
  have diff : ¬ SameRow Q x y :=
    fun eq => ro_strict w mn (ap_unique w (ap_compat w top.2.1 eq eq am_refl) high.2.1)
  exact ⟨f',H',y,n,z',v,T',S',F',G',a',b',A',N',U',V',j',l₁,add,next,after,high,least,
    fresh.1,fresh.2,fun l => diff ((future x rx).mp l),fun l => diff (am_rev ((past y ry).mp l)),
    future,out',in',later,band',gap,⟨q,pq,tq⟩,⟨q,pq,sq⟩,⟨u',pu,uu⟩⟩

#print axioms thermal_contact_memory
#print axioms thermal_feedback_stages
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

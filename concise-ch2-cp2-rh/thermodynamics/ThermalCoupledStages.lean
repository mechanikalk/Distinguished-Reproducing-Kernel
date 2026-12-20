import ThermalCoupledGrowth
import ThermalCoupledAt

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

/-- One pair of extrema from the blank and every positive
    continuation. The intervals come from the original mode cells
    on the very same collections as the ratio exchange. -/
theorem thermal_coupled_stages (w : rw_marked Q e o f M D P)
    (ee : Q e e) (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    (ci : rc_count Q e o i) (ni : ¬ SameRow Q i o) :
    ∃ E' x m z p, RetentionAfter Q e o K L (SameRow Q o) i E' ∧
      RadiusPeak Q e o E' x m ∧ NearestContact Q e o E' z p ∧ Q x z ∧
      rc_count Q e o m ∧ ¬ SameRow Q m o ∧ am_mul Q e o m p e ∧
      ∃ T S t u F G a b A N U V h l j,
        PeakRatio Q e o K L r s m T ∧ PeakRatio Q e o K L r s p S ∧
        ro_positive Q e o T ∧ ro_positive Q e o S ∧
        IntrinsicSum Q T T t ∧ IntrinsicSum Q S S u ∧ IntrinsicSum Q t u e ∧
        CoupledModes Q e o K L r s m p T S F G a b A N U V ∧
        am_mul Q e o s h k ∧ ro_positive Q e o h ∧
        IntrinsicSum Q A h l ∧ IntrinsicSum Q A A j ∧ EntropyBand Q e o A N l j ∧
        ∀ g, rc_count Q e o g → ¬ SameRow Q g o →
          ∃ f' H' y n z' v, IntrinsicSum Q i g f' ∧ RetentionAfter Q e o K L E' g H' ∧
            RetentionAfter Q e o K L (SameRow Q o) f' H' ∧ (∀ q, E' q → H' q) ∧
            RadiusPeak Q e o H' y n ∧ NearestContact Q e o H' z' v ∧ Q y z' ∧
            rc_count Q e o n ∧ am_mul Q e o n v e ∧ ro_less Q e o m n ∧ ro_less Q e o v p ∧
            ∃ T' S' t' u' F' G' a' b' A' N' U' V' h' l' j',
              PeakRatio Q e o K L r s n T' ∧ PeakRatio Q e o K L r s v S' ∧
              ro_positive Q e o T' ∧ ro_positive Q e o S' ∧
              IntrinsicSum Q T' T' t' ∧ IntrinsicSum Q S' S' u' ∧ IntrinsicSum Q t' u' e ∧
              CoupledModes Q e o K L r s n v T' S' F' G' a' b' A' N' U' V' ∧
              am_mul Q e o s h' k ∧ ro_positive Q e o h' ∧
              IntrinsicSum Q A' h' l' ∧ IntrinsicSum Q A' A' j' ∧ EntropyBand Q e o A' N' l' j' ∧
              (∃ z, K x x z ∧ H' z ∧ ro_less Q e o j z ∧ ro_less Q e o z n) ∧
              ro_less Q e o j A' ∧ ro_less Q e o j l' ∧
              (∀ c d i f, EntropyBand Q e o A N c d → EntropyBand Q e o A' N' i f → ro_less Q e o c f) ∧
              ro_less Q e o F F' ∧ ro_less Q e o G G' ∧ ro_less Q e o a a' ∧ ro_less Q e o b b' ∧
              ro_less Q e o A A' ∧ ro_less Q e o N N' ∧
              (∃ h, ro_positive Q e o h ∧ IntrinsicSum Q T h T' ∧ IntrinsicSum Q S' h S) ∧
              IntrinsicSum Q e U V ∧ IntrinsicSum Q e U' V' ∧
              ∃ h, ro_positive Q e o h ∧ IntrinsicSum Q U h U' ∧ IntrinsicSum Q V h V' := by
  obtain ⟨E',run⟩ := thermal_retention_exists K L (SameRow Q o) ci
  obtain ⟨_,x,m,z,p,cm,nm,_,_,top,_,_,_,_,_,_,mp,_,xz,_,near,_⟩ :=
    thermal_retained_contact w ee k' l' ni run
  obtain ⟨T,S,t,u,F,G,a,b,A,N,U,V,h,l,j,outer,inner,pt,ps,tt,ss,tu,pair,sh,ph,al,aa,band⟩ :=
    thermal_coupled_at w k' l' two three five cm nm mp
  refine ⟨E',x,m,z,p,run,top,near,xz,cm,nm,mp,T,S,t,u,F,G,a,b,A,N,U,V,h,l,j,
    outer,inner,pt,ps,tt,ss,tu,pair,sh,ph,al,aa,band,?_⟩
  intro g cg ng
  obtain ⟨f',ig⟩ := (an_group w).reversible.toProbeSum.total i g
  have nf := (ro_rise w (roc_nonnegative w ci) ⟨roc_nonnegative w cg,ng⟩ ig).2
  obtain ⟨H',next⟩ := thermal_retention_exists K L E' cg
  have after := thermal_retention_add w run next f' ig
  obtain ⟨_,y,n,z',v,cn,nn,_,_,high,_,_,_,_,_,_,nv,_,yz,_,least,_⟩ :=
    thermal_retained_contact w ee k' l' nf after
  obtain ⟨keep,q,r',_,last,_,_,_,grow⟩ := thermal_retention_growth w k' l' top next
  have mn := thermal_strict_weak w (grow ng).1 (high.2.2 q r' last.1 last.2.1)
  have vp := thermal_contact_order w ⟨roc_nonnegative w cm,nm⟩ mn mp nv
  obtain ⟨T',S',t',u',F',G',a',b',A',N',U',V',h',l₁,j',out',in',pt',ps',tt',ss',tu',later,
    sh',ph',al',aa',band'⟩ := thermal_coupled_at w k' l' two three five cn nn nv
  exact ⟨f',H',y,n,z',v,ig,next,after,keep,high,least,yz,cn,nv,mn,vp,
    T',S',t',u',F',G',a',b',A',N',U',V',h',l₁,j',out',in',pt',ps',tt',ss',tu',later,
    sh',ph',al',aa',band',
    thermal_coupled_growth w k' l' two three four nine cm cn nm mn mp nv tt ss tu tt' ss' tu' pair later
      top high next ng pt ps pt' ps' aa al' ph'⟩

#print axioms thermal_coupled_stages
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import ThermalMassState
import ThermalCoupledStages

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

/-- The two weighting procedures act on the same actual stages.
    The output supremum falls while the normalized product rises.
    Positive continuations exclude both as literal finite counts. -/
theorem thermal_mass_stages (w : rw_marked Q e o f M D P) (ee : Q e e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (five : IntrinsicSum Q r s k) (six : am_mul Q e o s r g)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    (gg : am_mul Q e o g g H)
    (ci : rc_count Q e o i) (ni : ¬ SameRow Q i o) :
    ∃ E' x m z p, RetentionAfter Q e o K L (SameRow Q o) i E' ∧
      RadiusPeak Q e o E' x m ∧ NearestContact Q e o E' z p ∧ Q x z ∧
      rc_count Q e o m ∧ ¬ SameRow Q m o ∧ am_mul Q e o m p e ∧
      ∃ T S F G a b A N U V l j n X₁ B₁ X₂ B₂ Z,
        PeakRatio Q e o K L r s m T ∧ PeakRatio Q e o K L r s p S ∧
        CoupledModes Q e o K L r s m p T S F G a b A N U V ∧
        EntropyBand Q e o A N l j ∧
        am_mul Q e o n T m ∧ am_mul Q e o n S e ∧
        ro_positive Q e o Z ∧ ro_less Q e o Z e ∧ ¬ rc_count Q e o Z ∧
        (∃ v, EmittedProduct Q e o K L n m e
          (TotalReport Q e o X₁ B₁) (TotalReport Q e o X₂ B₂) v ∧
          ro_positive Q e o v ∧ ro_less Q e o v Z) ∧
        (∀ t, (∀ v, EmittedProduct Q e o K L n m e
          (TotalReport Q e o X₁ B₁) (TotalReport Q e o X₂ B₂) v → RadialLe Q e o v t) ↔
          RadialLe Q e o Z t) ∧
        (∃ t u, am_mul Q e o H Z t ∧ am_mul Q e o s t u ∧ IntrinsicSum Q G u s) ∧
        ∀ w', rc_count Q e o w' → ¬ SameRow Q w' o →
          ∃ f' H' y m' z' p', IntrinsicSum Q i w' f' ∧ RetentionAfter Q e o K L E' w' H' ∧
            RetentionAfter Q e o K L (SameRow Q o) f' H' ∧ (∀ q, E' q → H' q) ∧
            RadiusPeak Q e o H' y m' ∧ NearestContact Q e o H' z' p' ∧ Q y z' ∧
            rc_count Q e o m' ∧ am_mul Q e o m' p' e ∧ ro_less Q e o m m' ∧ ro_less Q e o d m' ∧
            ∃ T' S' F' G' a' b' A' N' U' V' l' j' n' Y₁ C₁ Y₂ C₂ Z',
              PeakRatio Q e o K L r s m' T' ∧ PeakRatio Q e o K L r s p' S' ∧
              CoupledModes Q e o K L r s m' p' T' S' F' G' a' b' A' N' U' V' ∧
              EntropyBand Q e o A' N' l' j' ∧ ro_less Q e o j l' ∧
              am_mul Q e o n' T' m' ∧ am_mul Q e o n' S' e ∧
              ro_positive Q e o Z' ∧ ¬ rc_count Q e o Z' ∧
              (∀ t, (∀ v, EmittedProduct Q e o K L n' m' e
                (TotalReport Q e o Y₁ C₁) (TotalReport Q e o Y₂ C₂) v → RadialLe Q e o v t) ↔
                RadialLe Q e o Z' t) ∧
              (∃ t u, am_mul Q e o H Z' t ∧ am_mul Q e o s t u ∧ IntrinsicSum Q G' u s) ∧
              ro_less Q e o G G' ∧ ro_less Q e o N N' ∧ ¬ rc_count Q e o N' ∧
              ro_less Q e o Z' Z ∧
              ∃ t q h u v, am_mul Q e o t Z' Z ∧ RadialCell Q e o t q h ∧
                IntrinsicSum Q F u F' ∧ IntrinsicSum Q A v A' ∧
                ro_positive Q e o h ∧ ro_less Q e o h u ∧ ro_less Q e o u v ∧
                ∀ i k, RadialBand Q e o t i k → ro_less Q e o i v := by
  obtain ⟨E',x,m,z,p,run,top,near,xz,cm,nm,mp,T,S,_,_,F,G,a,b,A,N,U,V,_,l,j,
    outer,inner,_,_,_,_,_,pair,_,_,_,_,band,later⟩ :=
    thermal_coupled_stages w ee k' l' two three five four nine ci ni
  obtain ⟨_,n,X₁,B₁,_,X₂,B₂,_,Z,_,_,_,tm,se,_,_,_,pz,_,sample,sup,ze,nz,_,pf,ra,ab,
    exchange,_,_,_,_,_,sf,xc,dz,li,_⟩ :=
    thermal_mass_state w k' l' two three five six four nine gg cm nm mp outer inner pair
  refine ⟨E',x,m,z,p,run,top,near,xz,cm,nm,mp,T,S,F,G,a,b,A,N,U,V,l,j,n,X₁,B₁,X₂,B₂,Z,
    outer,inner,pair,band,tm,se,pz,ze,nz,sample,sup,exchange,?_⟩
  intro w' cw nw
  obtain ⟨f',H',y,m',z',p',plus,next,after,keep,high,least,yz,cn,nv,mn,_,
    T',S',_,_,F',G',a',b',A',N',U',V',_,l₀,j',out',in',_,_,_,_,_,pair',_,_,_,_,band',
    _,_,apart,_,_,grow,aa,bb,_,nn,_⟩ := later w' cw nw
  have dn := thermal_mass_later_peak w k' l' two three four nine top high next nw cm nm
  have nm' := ((ro_pos_iff w).mpr (ro_trans w
    ((ro_pos_iff w).mp ⟨roc_nonnegative w cm,nm⟩) mn)).2
  obtain ⟨_,n',Y₁,C₁,_,Y₂,C₂,_,Z',_,_,_,tm',se',_,_,_,pz',_,_,sup',_,nz',divides,_,ra',ab',
    exchange',_,_,_,_,_,sf',yc,dv,nj,_⟩ :=
    thermal_mass_state w k' l' two three five six four nine gg cn nm' nv out' in' pair'
  exact ⟨f',H',y,m',z',p',plus,next,after,keep,high,least,yz,cn,nv,mn,dn,
    T',S',F',G',a',b',A',N',U',V',l₀,j',n',Y₁,C₁,Y₂,C₂,Z',out',in',pair',band',apart,tm',se',
    pz',nz',sup',exchange',grow,nn,fun count => thermal_no_large_divisor w cn dn (divides count),
    thermal_mass_order w two three four nine pf ra ab ra' ab' aa bb sf xc dz li sf' yc dv nj⟩

#print axioms thermal_mass_stages
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

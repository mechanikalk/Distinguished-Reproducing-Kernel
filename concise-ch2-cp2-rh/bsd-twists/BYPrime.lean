import BYBound
import BYCritical

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}


variable {g h A B C D' E F G H J N R S T U V W Y Z : X}

theorem by_decide (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e n)
    (en : IntrinsicSum Q e n q) (hd : rc_count Q e o d)
    (cube : hs_cube Q e o d c) (hp : CountPrime Q e o p) :
    BQCritical Q e o p c ∨ ¬ BQCritical Q e o p c := by
  have crit := by_critical w two en hd cube hp
  rcases hs_row_cases w p n with pn|np
  · exact .inl (crit.mpr (.inl pn))
  rcases hs_row_cases w p q with pq|nq
  · exact .inl (crit.mpr (.inr (.inl pq)))
  rcases cd_decide w hp.1 hd with pd|miss
  · exact .inl (crit.mpr (.inr (.inr pd)))
  exact .inr (fun hit => miss (((crit.mp hit).resolve_left np).resolve_left nq))

/-- Keep the measured terms without prescribing the critical primes.
    The same reading can now be used across different constants. -/
def BYPrime (Q : X → X → Prop) (e o i c p : X) : Prop :=
  (BQCritical Q e o p c ∨ ¬ BQCritical Q e o p c) ∧
  ∃ m R N z T, am_mul Q e o p p m ∧ BQGrid Q e o p m ∧
    BQCount Q e o p c N ∧ rc_count Q e o N ∧ ¬ SameRow Q N o ∧
    (∀ b, BQCount Q e o p c b → SameRow Q N b) ∧
    IntrinsicSum Q e p R ∧ IntrinsicSum Q N z o ∧ IntrinsicSum Q N T R ∧
    (∀ a l, CountRead Q e o (BQHit Q e o p c) m a l →
      IntrinsicSum Q a T p ∧ ¬ SameRow Q a o ∧ (∀ d, IntrinsicSum Q p p d → Smaller Q e o a d) ∧
      ∀ s t b, Aligned Q e s → HVAt Q (HVNext Q e o (HVId e o) p) s s t b →
        (IntrinsicSum Q a t p ↔ BIShift Q e o (HVNext Q e o (HVId e o) p) s e N)) ∧
    BQTerms Q e o p z T ∧ BQArea Q e o p N z T (HVNext Q e o (HVId e o) p) ∧
    (BSDOrderOne Q o (HVNext Q e o (HVId e o) p) z ↔ SameRow Q N R) ∧
    ¬ BIShift Q e o (HVNext Q e o (HVId e o) p) z e o ∧
    ∀ a, PrimeEquation Q e o i a → NormAt Q e o a p →
      HVSequence Q e o i a (HVNext Q e o (HVId e o) p) ∧
      ∀ C, HVSequence Q e o i a C → BQArea Q e o p N z T C

theorem by_prime (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e n)
    (en : IntrinsicSum Q e n q) (hd : rc_count Q e o d) (cube : hs_cube Q e o d c)
    (hp : CountPrime Q e o p) : BYPrime Q e o i c p := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨j,nn,nj⟩ := id cube
  have hc := count_mul w hd (count_mul w hd hd nn) nj
  obtain ⟨m,_,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨N,read,hN,nN,single⟩ := bq_count w hp.1 hp.2.1 hc
  obtain ⟨R,ep⟩ := plus e p
  obtain ⟨z,Nz⟩ := grp.reversible.onto N o
  obtain ⟨T,Rz⟩ := plus R z
  have NT := an_swap w (defect_assoc w Rz (an_swap w Nz)
    (grp.reversible.toProbeSum.zero (ra_origin w) R).2)
  have rz := az_diff_axis w (cd_axis w hN) (am_null w) Nz
  have area := bq_area w (cd_axis w hp.1) rz ep Rz Nz
  have test := bq_distinguish w area nN NT
  have grid := bq_grid w hp.1 hp.2.1 pp
  refine ⟨by_decide w two en hd cube hp,m,R,N,z,T,pp,grid,
    read,hN,nN,single,ep,Nz,NT,
    ?_,?_,area,test.1,test.2,?_⟩
  · intro a l hits
    have affine := bq_affine w (cd_axis w hp.1) ep NT single pp hits
    have bound := fun b (sum : IntrinsicSum Q p p b) => by_bound w two hd cube hp grid hits sum
    obtain ⟨d,sum⟩ := plus p p
    exact ⟨affine.1,(bound d sum).1,fun _ sum' => (bound _ sum').2,affine.2⟩
  · obtain ⟨l,a,t,sq,hits,_⟩ := read
    have affine := bq_affine w (cd_axis w hp.1) ep NT single sq hits
    obtain ⟨d,sum⟩ := plus p p
    have bound := by_bound w two hd cube hp (bq_grid w hp.1 hp.2.1 sq) hits sum
    exact bq_terms w hp rz ep Rz (count_read_counts w hits).2.1 bound.1 sum bound.2 affine.1
  intro a ha norm
  exact ⟨fun _ base step => step e (HVId e o) a a p base ha
    (am_one_right w (gaussian_axis w ha.1)) norm,
    fun _ seq => bq_order w hi ha norm seq rz ep Rz Nz⟩

#print axioms by_decide
#print axioms BYPrime
#print axioms by_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

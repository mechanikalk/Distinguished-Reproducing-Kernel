import BQMatch
import BQBound
import BQPower
import BQGrid
import BQCritical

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


variable {g h A B D' E F G H J N R S T U V W Y Z : X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- The two orders of evaluation already differ on a single step.
    A simple trace zero says exactly that the projective count is p+1.
    Even there the shifted determinant itself stays live at the unit. -/
theorem bq_distinguish (w : rw_marked Q e o f M D P)
    (area : BQArea Q e o p N z T C) (nN : ¬ SameRow Q N o)
    (NT : IntrinsicSum Q N T q) :
    (BSDOrderOne Q o C z ↔ SameRow Q N q) ∧ ¬ BIShift Q e o C z e o := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  constructor
  · constructor
    · rintro ⟨b,read,_⟩
      exact (rc_add_zero w (am_rev ((area.2.2.1 o b).mp read).1)).mp NT
    intro Nq
    have to' := (an_group w).cancel NT (zero N).2 (am_rev Nq)
    exact ⟨e,(area.2.2.1 o e).mpr ⟨am_rev to',am_refl⟩,am_one_live w⟩
  intro blank
  obtain ⟨r,px⟩ := (an_group w).reversible.toProbeSum.total p e
  have law := (area.2.2.2 e am_unit).2
  have yes := (law e T r N am_one_left am_one_left px).mp area.1
  have no := (law e T r o am_one_left am_one_left px).mp blank
  exact nN ((an_group w).cancel (an_swap w yes) (an_swap w no) am_refl)

/-- At each count prime p, use exactly one count on the chosen curve.
    The two critical primes are reported as part of the result. -/
def BQPrime (Q : X → X → Prop) (e o i n q c p : X) : Prop :=
  (BQCritical Q e o p c ↔ SameRow Q p n ∨ SameRow Q p q) ∧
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

theorem bq_prime (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (prime : CountPrime Q e o n) (two : IntrinsicSum Q e e n)
    (en : IntrinsicSum Q e n q) (cube : hs_cube Q e o n c)
    (first : FibrePoint Q e o c e q) (hp : CountPrime Q e o p) : BQPrime Q e o i n q c p := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨j,nn,nj⟩ := id cube
  have hc := count_mul w prime.1 (count_mul w prime.1 prime.1 nn) nj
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
  refine ⟨bq_critical w prime two en cube hp,m,R,N,z,T,pp,grid,
    read,hN,nN,single,ep,Nz,NT,
    ?_,?_,area,test.1,test.2,?_⟩
  · intro a l hits
    have affine := bq_affine w (cd_axis w hp.1) ep NT single pp hits
    have bound := fun d (sum : IntrinsicSum Q p p d) => bq_bound w two en cube first hp grid hits sum
    obtain ⟨d,sum⟩ := plus p p
    exact ⟨affine.1,(bound d sum).1,fun _ sum' => (bound _ sum').2,affine.2⟩
  · obtain ⟨l,a,t,sq,hits,_⟩ := read
    have affine := bq_affine w (cd_axis w hp.1) ep NT single sq hits
    obtain ⟨d,sum⟩ := plus p p
    have bound := bq_bound w two en cube first hp (bq_grid w hp.1 hp.2.1 sq) hits sum
    exact bq_terms w hp rz ep Rz (count_read_counts w hits).2.1 bound.1 sum bound.2 affine.1
  intro a ha norm
  exact ⟨fun _ base step => step e (HVId e o) a a p base ha
    (am_one_right w (gaussian_axis w ha.1)) norm,
    fun _ seq => bq_order w hi ha norm seq rz ep Rz Nz⟩

#print axioms bq_distinguish
#print axioms BQPrime
#print axioms bq_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

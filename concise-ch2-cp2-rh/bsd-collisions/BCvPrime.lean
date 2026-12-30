import BCvSigns
import BCvConic
import BCvShared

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Recover the signed displacement from the count used to define
    the coefficient, including the original point at infinity. -/
theorem bcv_trace (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (fp : BUCoeff Q e o A B h p a) :
    Whole Q e o a ∧ ∃ m c k, am_mul Q e o p p m ∧
      CountRead Q e o (BUHit Q e o A B p) m c k ∧ IntrinsicSum Q c a p := by
  have law := bu_law w hA hB hh
  have ha := (bu_data w law).2.1 p a hp.1 hp.2.1 fp
  obtain ⟨N,grid,hN,_⟩ := bu_count w hA hB hp
  obtain ⟨R,ep⟩ := (an_group w).reversible.toProbeSum.total e p
  obtain ⟨b,first,Nb⟩ := bu_prime w hp hN grid keep ep
  have ba := bu_unique w law first fp
  obtain ⟨m,c,k,sq,scan,ce⟩ := grid
  have ca := an_swap w (az_difference w ((ag_rows w am_refl ba am_refl).mp Nb)
    ep (an_swap w ce))
  exact ⟨ha,m,c,k,sq,scan,ca⟩

/-- The two readings are made on the same square. For a retained
    prime away from 3 and A, the actual signed prime coefficient obeys
    3 |a| ≤ 2 (p+2). Neither independence nor a growth test is used. -/
theorem bcv_prime (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (na : ¬ BVNull Q e o p A)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e v)
    (good : ¬ CountDvd Q e o p v)
    (fp : BUCoeff Q e o A B h p a) (va : am_mul Q e o v a z)
    (pu : IntrinsicSum Q p u r) (ur : am_mul Q e o u r l) : Box Q e o z l := by
  have hu := rc_succ (count_one w) two
  have hv := rc_succ hu three
  obtain ⟨ha,m,c,_,sq,scan,ca⟩ := bcv_trace w hA hB hh hp keep fp
  obtain ⟨d,_,pairs⟩ := bcv_read w hp hA (count_mul w hp.1 hp.1 sq)
  have cost := bcv_total w hA hB hp two three sq scan pairs
  have dr := bcv_conic w hp na two three good sq pairs pu
  obtain ⟨y,_,ud⟩ := cd_mul w hu (count_read_counts w pairs).2.1
  exact be_extent w (be_mono w hu dr ud ur) (bcv_signs w hp.1 ha two hv ca cost va ud)


/-- A retained odd prime away from 2B obeys 4 |a| ≤ 3 (p+2),
    including when the linear term is zero. -/
theorem bcv_pair_bound (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (BB : IntrinsicSum Q B B E) (ne : ¬ BVNull Q e o p E)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e v)
    (four : IntrinsicSum Q u u t) (odd : ¬ CountDvd Q e o p u)
    (fp : BUCoeff Q e o A B h p a) (ta : am_mul Q e o t a z)
    (pu : IntrinsicSum Q p u r) (vr : am_mul Q e o v r l) : Box Q e o z l := by
  have hv := rc_succ (rc_succ (count_one w) two) three
  obtain ⟨ha,m,c,_,sq,scan,ca⟩ := bcv_trace w hA hB hh hp keep fp
  obtain ⟨d,_,circle,dr⟩ := bcv_circle w hp (whole_add w hB hB BB) ne two odd sq pu
  have cost := bcv_shared w hA hB hp BB two three sq scan circle
  obtain ⟨y,_,vd⟩ := cd_mul w hv (count_read_counts w circle).2.1
  exact be_extent w (be_mono w hv dr vd vr)
    (bcv_mirror_signs w hp.1 ha two three ca cost four ta vd)

#print axioms bcv_trace
#print axioms bcv_prime
#print axioms bcv_pair_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import OPNonaLengthRoot

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The full power of three has reading a power of p.
    Thus it inherits the return of p modulo 3⁴. Its predecessor
    contains exactly one three, leaving 3³ in the length. -/
theorem op_nona_length_order {N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (tt : am_mul Q e o t t N) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (ke : IntrinsicSum Q k e j) (ot : ¬ CountDvd Q e o d t) (tm : CountDvd Q e o t m)
    (base : DivisorRead Q e o m c u) (na : am_mul Q e o N a u)
    (tn : am_mul Q e o t N v) (tv : am_mul Q e o t v r)
    (rb : CountDvd Q e o r b) : CountDvd Q e o v j := by
  have ht := count_prime_three w two three
  obtain ⟨ha,_,hb⟩ := count_read_counts w first.2
  obtain ⟨n,y,x,i,g,l,z,tally,full,_,_,scan,rest,tg,gz⟩ := op_split_read w ht base
  obtain ⟨hy,_,hg⟩ := count_read_counts w scan.2
  have hz := (count_read_counts w rest.2).2.2
  have ga := op_nona_length_peel w ht tt ha na hg tg ⟨z,hz,gz⟩
  obtain ⟨q,pq⟩ := op_local_factor w hp pow hg ga
  obtain ⟨f',_,fg⟩ := (rc_cases hg).resolve_left (divisor_prefix_live w hy scan.2 scan.1).2
  obtain ⟨s,hs,ts,miss⟩ := op_sum_predecessor w ht full scan
    ((multiplicity_support w ht tally).mp tm) am_refl fg
  obtain ⟨i',hi,ie⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨a',_,pa⟩ := cd_mul w hp.1 ha
  obtain ⟨x',_,ib⟩ := cd_mul w hi hb
  have ex := an_swap w (op_geometric w hp pow first ie pa ib)
  obtain ⟨b',hb',rb'⟩ := cd_trans w rb ⟨i',hi,aq_comm w ib (cd_axis w hb)⟩
  have sq := rpow_succ (rpow_one w (cd_axis w ht.1)) two tt
  have cube := rpow_succ sq three tn
  obtain ⟨hv,nv⟩ := tally_input w ((multiplicity_power w ht cube t).1 am_refl)
  have hr := count_mul w ht.1 hv tv
  have nr := aq_live w tv ht.2.1 nv
  have ae := residue_symm (residue_add_multiple w (count_one w) hr nr hb' rb' ex)
  obtain ⟨z',_,gj,ze⟩ := op_local_iterate w hr nr (rpow_succ pow ke pa) ae pq
  exact op_return_order w two ht ot cube ht.1 ht.2.1 (cd_self w ht.1) hs miss
    ts (an_swap w fg) tv gj ze

#print axioms op_nona_length_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

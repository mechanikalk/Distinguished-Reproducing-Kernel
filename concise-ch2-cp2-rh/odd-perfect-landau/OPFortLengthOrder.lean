import OPFortLengthRoot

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

/-- A full power of q in r has reading a power of p. It inherits
    the return modulo q³. Its predecessor contains exactly one q,
    leaving two copies of q in the length. -/
theorem op_fort_length_order (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (ke : IntrinsicSum Q k e j) (hq : CountPrime Q e o q)
    (oq : ¬ CountDvd Q e o d q) (qr : CountDvd Q e o q r)
    (rest : DivisorRead Q e o r c v) (va : CountDvd Q e o v a)
    (qq : am_mul Q e o q q u) (qu : am_mul Q e o q u m)
    (mb : CountDvd Q e o m b) : CountDvd Q e o u j := by
  obtain ⟨ha,_,hb⟩ := count_read_counts w first.2
  obtain ⟨n,y,x,i,g,l,z,tn,full,_,_,scan,other,_,gz⟩ := op_split_read w hq rest
  obtain ⟨hy,_,hg⟩ := count_read_counts w scan.2
  have hz := (count_read_counts w other.2).2.2
  have ga := cd_trans w (show CountDvd Q e o g v from ⟨z,hz,gz⟩) va
  obtain ⟨t,pt⟩ := op_local_factor w hp pow hg ga
  obtain ⟨f',_,fg⟩ := (rc_cases hg).resolve_left (divisor_prefix_live w hy scan.2 scan.1).2
  obtain ⟨s,hs,qs,miss⟩ := op_sum_predecessor w hq full scan
    ((multiplicity_support w hq tn).mp qr) am_refl fg
  obtain ⟨i',hi,ie⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨a',_,pa⟩ := cd_mul w hp.1 ha
  obtain ⟨x',_,ib⟩ := cd_mul w hi hb
  have ex := an_swap w (op_geometric w hp pow first ie pa ib)
  obtain ⟨b',hb',mb'⟩ := cd_trans w mb ⟨i',hi,aq_comm w ib (cd_axis w hb)⟩
  have hm := count_mul w hq.1 (count_mul w hq.1 hq.1 qq) qu
  have nm := aq_live w qu hq.2.1 (aq_live w qq hq.2.1 hq.2.1)
  have ae := residue_symm (residue_add_multiple w (count_one w) hm nm hb' mb' ex)
  obtain ⟨z',_,gj,ze⟩ := op_local_iterate w hm nm (rpow_succ pow ke pa) ae pt
  have square := rpow_succ (rpow_one w (cd_axis w hq.1)) two qq
  exact op_return_order w two hq oq square hq.1 hq.2.1 (cd_self w hq.1) hs miss
    qs (an_swap w fg) qu gj ze

#print axioms op_fort_length_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

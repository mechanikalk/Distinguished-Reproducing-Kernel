import OPSeptLengthRoot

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

/-- Let q divide m and σ(m) = q p^k. If q³ divides σ(p^k),
    the reading of the full power of q returns at length k+1
    modulo q³. Its predecessor contains just one q. -/
theorem op_sept_length_order (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (ke : IntrinsicSum Q k e j) (hq : CountPrime Q e o q)
    (oq : ¬ CountDvd Q e o d q) (qm : CountDvd Q e o q m)
    (base : DivisorRead Q e o m c u) (qa : am_mul Q e o q a u)
    (qq : am_mul Q e o q q r) (qr : am_mul Q e o q r v)
    (vb : CountDvd Q e o v b) : CountDvd Q e o r j := by
  obtain ⟨ha,_,hb⟩ := count_read_counts w first.2
  obtain ⟨n,y,x,i,g,l,z,tn,full,_,_,scan,rest,qg,gz⟩ := op_split_read w hq base
  obtain ⟨hy,_,hg⟩ := count_read_counts w scan.2
  have hz := (count_read_counts w rest.2).2.2
  have ga := op_peel w hq ha qa hg qg ⟨z,hz,gz⟩
  obtain ⟨t,pt⟩ := op_local_factor w hp pow hg ga
  obtain ⟨f',_,fg⟩ := (rc_cases hg).resolve_left (divisor_prefix_live w hy scan.2 scan.1).2
  obtain ⟨s,hs,qs,miss⟩ := op_sum_predecessor w hq full scan
    ((multiplicity_support w hq tn).mp qm) am_refl fg
  obtain ⟨i',hi,ie⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨a',_,pa⟩ := cd_mul w hp.1 ha
  obtain ⟨x',_,ib⟩ := cd_mul w hi hb
  have ex := an_swap w (op_geometric w hp pow first ie pa ib)
  obtain ⟨b',hb',vb'⟩ := cd_trans w vb ⟨i',hi,aq_comm w ib (cd_axis w hb)⟩
  have hv := count_mul w hq.1 (count_mul w hq.1 hq.1 qq) qr
  have nv := aq_live w qr hq.2.1 (aq_live w qq hq.2.1 hq.2.1)
  have ae := residue_symm (residue_add_multiple w (count_one w) hv nv hb' vb' ex)
  obtain ⟨z',_,gj,ze⟩ := op_local_iterate w hv nv (rpow_succ pow ke pa) ae pt
  have square := rpow_succ (rpow_one w (cd_axis w hq.1)) two qq
  exact op_return_order w two hq oq square hq.1 hq.2.1 (cd_self w hq.1) hs miss
    qs (an_swap w fg) qr gj ze

#print axioms op_sept_length_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

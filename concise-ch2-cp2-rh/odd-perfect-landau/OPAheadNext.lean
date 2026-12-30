import OPAheadFirst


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


/-- The first later even input sharing a prime with n. The
    input y fixes the start of the scan, with no prescribed end. -/
def OPAheadNext (Q : X → X → Prop) (e o d y n x : X) : Prop :=
  rc_count Q e o x ∧ CountDvd Q e o d x ∧ Smaller Q e o y x ∧
    (∃ b z p, am_mul Q e o x x b ∧ IntrinsicSum Q b e z ∧ CountPrime Q e o p ∧
      CountDvd Q e o p n ∧ CountDvd Q e o p z) ∧
    ∀ t u v, rc_count Q e o t → CountDvd Q e o d t → Smaller Q e o y t → Smaller Q e o t x →
      am_mul Q e o t t u → IntrinsicSum Q u e v → CountCoprime Q e o n v

/-- Translating by two copies of the norm gives a witness before
    any distinction between prime and composite is made. -/
theorem op_ahead_next (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hy : rc_count Q e o y)
    (ny : ¬ SameRow Q y o) (dy : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n) :
    ∃ x, OPAheadNext Q e o d y n x := by
  have one := count_one w
  have hc := count_mul w hy hy yy
  have hn := rc_succ hc ce
  have nn := roc_live w hc ce
  have ne : ¬ SameRow Q n e := fun eq => aq_live w yy ny ny
    (rc_injective w ce ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 eq)
  obtain ⟨p,hp,pn⟩ := count_prime_factor w hn nn ne
  have hd := rc_succ one two
  obtain ⟨j,hj,dn⟩ := cd_mul w hd hn
  obtain ⟨z,yj⟩ := (an_group w).reversible.toProbeSum.total y j
  have hz := count_add w hy hj yj
  have yz : Smaller Q e o y z := ⟨j,hj,aq_live w dn (roc_live w one two) nn,yj⟩
  obtain ⟨a,_,zz⟩ := cd_mul w hz hz
  obtain ⟨b,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  have eq := residue_add_multiple w hy hn nn hd (aq_comm w dn (cd_axis w hn)) yj
  have nb := residue_add_right w hn nn (residue_mul w hn nn eq eq yy zz) one ce ae
  obtain ⟨x,u,v,q,hx,dx,yx,_,xx,ue,hq,qn,qv,first⟩ :=
    op_ahead_first w two hy yz hn hz (cd_add w dy ⟨n,hn,dn⟩ yj) zz ae hp pn
      (cd_trans w pn (residue_dvd_transport w hn nb (cd_self w hn)))
  exact ⟨x,hx,dx,yx,⟨u,v,q,xx,ue,hq,qn,qv⟩,first⟩

theorem op_ahead_min (w : rw_marked Q e o f M D P)
    (next : OPAheadNext Q e o d y n x) (hz : rc_count Q e o z) (dz : CountDvd Q e o d z)
    (yz : Smaller Q e o y z) (zz : am_mul Q e o z z a) (ae : IntrinsicSum Q a e b)
    (hp : CountPrime Q e o p) (pn : CountDvd Q e o p n) (pb : CountDvd Q e o p b) :
    Within Q e o x z :=
  (op_bound w next.1 hz).resolve_right fun zx =>
    hp.2.2.1 (next.2.2.2.2 z a b hz dz yz zx zz ae p hp.1 pn pb)

theorem op_ahead_unique (w : rw_marked Q e o f M D P)
    (one : OPAheadNext Q e o d y n x) (other : OPAheadNext Q e o d y n z) :
    SameRow Q x z := by
  obtain ⟨a,b,p,xx,ae,hp,pn,pb⟩ := id one.2.2.2.1
  obtain ⟨A,B,q,zz,be,hq,qn,qb⟩ := id other.2.2.2.1
  exact count_bound_antisymm w
    (op_ahead_min w one other.1 other.2.1 other.2.2.1 zz be hq qn qb)
    (op_ahead_min w other one.1 one.2.1 one.2.2.1 xx ae hp pn pb)

#print axioms OPAheadNext
#print axioms op_ahead_next
#print axioms op_ahead_min
#print axioms op_ahead_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

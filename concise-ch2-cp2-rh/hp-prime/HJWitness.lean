import HJCenter

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

/-- A single actual state, its centered parameter and the two walks.
    The last clause rules out a second walk giving zero at the square. -/
def HJHit (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i p n h : X) : Prop :=
  ∃ d U V c v t s a m z b u j,
    am_mul Q e o i h d ∧ HOEigen Q e o K L p h U V ∧
    IntrinsicSum Q c c e ∧ IntrinsicSum Q v v h ∧ am_star Q e o v v ∧
    am_mul Q e o i v t ∧ IntrinsicSum Q c t s ∧ Aligned Q e s ∧ am_star Q e o s a ∧
    IntrinsicSum Q s a e ∧ IntrinsicSum Q a d s ∧
    (∀ l, IntrinsicSum Q l l h → SameRow Q l v) ∧
    am_mul Q e o p p m ∧ am_mul Q e o d d z ∧
    IntrinsicSum Q e b o ∧ IntrinsicSum Q n u o ∧ IntrinsicSum Q u u j ∧
    ProbeWalk Q e o K L i d p b z e e ∧ ProbeTrace Q e o K L i d p o ∧
    ProbeWalk Q e o K L i d m u o o u ∧ ProbeTrace Q e o K L i d m j ∧
    ¬ SameRow Q j o ∧ ¬ ProbeTrace Q e o K L i d m o

theorem hj_hit (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q)
    (hh : am_mul Q e o h h q) : HJHit Q e o K L i p n h := by
  have norm : NormAt Q e o p n := ⟨r,pr,pn⟩
  obtain ⟨U,V,ev⟩ := (ho_live w k' l' pr pn en).mpr hh
  have real := ht_real w (ho_idx w) ((ho_full w k' l' pr pn en).mp ev).2
  obtain ⟨d,ih,_⟩ := am_total w (turn_axis w hi) h
  obtain ⟨c,v,t,s,a,cc,vv,rv,it,ct,rs,sa,add,ad,uniq⟩ := hj_center w hi ih real
  obtain ⟨m,pp,_⟩ := am_total w (ad_axis w pn) p
  obtain ⟨z,qz,_⟩ := (an_group w).inverse q
  obtain ⟨_,em,ii⟩ := id hi
  have dd := aq_quad w ii hh ih ih (sign_mul w em qz)
  obtain ⟨f',fr,_⟩ := frame_complete w (ap_scalar w am_unit) (am_one_live w)
  obtain ⟨b,u,j,eb,nu,uj,first,lead,second,next,live⟩ :=
    hj_double w k' l' hi hp norm dd en qz pp fr
  refine ⟨d,U,V,c,v,t,s,a,m,z,b,u,j,ih,ev,cc,vv,rv,it,ct,rs,sa,add,ad,uniq,pp,dd,
    eb,nu,uj,first,lead,second,next,live,?_⟩
  intro alt
  obtain ⟨_,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have square := rpow_succ (rpow_one w (ad_axis w pn)) two pp
  exact live (hj_agree w k' l' hi hp norm dd square am_refl next alt)

#print axioms HJHit
#print axioms hj_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

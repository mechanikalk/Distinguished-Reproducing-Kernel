import RHGapBound

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J U V W Y Z : X}

/-- Even when the word and the endpoint change with the tolerance,
    arbitrarily small normalized trace norm forces the line. -/
theorem gap_small (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rs : Aligned Q e s)
    (small : ∀ b, ro_positive Q e o b → ∃ c z y t l k h a, Casimir Q e o s c ∧
        IntrinsicSum Q c e z ∧ PathTrace Q e o S K L z y t ∧ NormAt Q e o y l ∧
        IntrinsicSum Q e l k ∧ NormAt Q e o t h ∧ am_mul Q e o k b a ∧ ro_less Q e o h a) :
    Critical Q e o s := by
  have group := an_group w
  obtain ⟨_,_,_,_,r,_,_,_,_,_,pr,line,all⟩ := gap_bound w hi eq k' l' rs
  rcases ro_cases w r with zero|live
  · exact line.mp zero
  obtain ⟨two,ee⟩ := group.reversible.toProbeSum.total e e
  have pt := ro_rise w (ro_unit w).1 (ro_unit w) ee
  obtain ⟨b,u,v,pb,pu,pv,bu,bv⟩ := gap_min w ⟨pr,live⟩ pt
  obtain ⟨c,z,y,t,l,k,h,a,cs,shift,path,nl,el,tt,kb,lt⟩ := small b pb
  obtain ⟨pl,step⟩ := all c z y t l k h cs shift path nl el tt
  have pk := ro_add w (ro_unit w).1 pl.1 el
  apply False.elim
  rcases step with ⟨et,kt⟩|⟨E,q,kr,pq,Eq⟩
  · have ktwo := am_move w kt am_refl (group.single et ee) am_refl
    exact gap_exclude w pk pv bv kb ktwo ro_zero
      (group.reversible.toProbeSum.zero (ra_origin w) h).2 lt
  exact gap_exclude w pk pu bu kb kr pq Eq lt

/-- Any actual trace zero meets the small-trace test on its original
    word. In particular the quantified tolerance condition is inhabited. -/
theorem gap_exact (w : rw_marked Q e o f M D P)
    (cs : Casimir Q e o s c) (shift : IntrinsicSum Q c e z)
    (path : PathTrace Q e o S K L z y t) (closed : SameRow Q t o)
    (nl : NormAt Q e o y l) :
    ∀ b, ro_positive Q e o b → ∃ c z y t l k h a, Casimir Q e o s c ∧
        IntrinsicSum Q c e z ∧ PathTrace Q e o S K L z y t ∧ NormAt Q e o y l ∧
        IntrinsicSum Q e l k ∧ NormAt Q e o t h ∧ am_mul Q e o k b a ∧ ro_less Q e o h a := by
  intro b pb
  obtain ⟨k,el⟩ := (an_group w).reversible.toProbeSum.total e l
  have pk := ro_rise w (ro_diag w (norm_pair_axis w nl)) (ro_unit w) (an_swap w el)
  obtain ⟨a,kb,_⟩ := am_total w (am_star_axis w (ro_self w pk.1)) b
  have pa : ro_positive Q e o a := ⟨ro_product w pk.1 pb.1 kb,aq_live w kb pk.2 pb.2⟩
  have tt : NormAt Q e o t o := ⟨o,am_star_move w am_star_zero (am_rev closed) am_refl,
    am_move w am_zero_left (am_rev closed) am_refl am_refl⟩
  exact ⟨c,z,y,t,l,k,o,a,cs,shift,path,nl,el,tt,kb,(ro_pos_iff w).mp pa⟩

#print axioms gap_small
#print axioms gap_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

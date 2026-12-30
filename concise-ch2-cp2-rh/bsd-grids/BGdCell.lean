import BGdLift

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

/-- Take a hit from the original returned square. Clear both readings
    by the same positive count. They are required to fit separately
    in the prime range. Their equality is not part of this test. -/
def BGdCell (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
    (A B p m x y : X) : Prop :=
  ZRational Q e o x ∧ ZRational Q e o y ∧
  ∃ t r s l u v d a b, BVCell Q e o p x y t ∧
    BQSeen Q e o (BBHit Q e o f K L A B p) m t ∧
    hs_cube Q e o x r ∧ am_mul Q e o A x s ∧
    IntrinsicSum Q r s l ∧ IntrinsicSum Q l B u ∧ am_mul Q e o y y v ∧
    rc_count Q e o d ∧ ¬ SameRow Q d o ∧ am_mul Q e o d u a ∧ am_mul Q e o d v b ∧
    rc_count Q e o a ∧ Smaller Q e o a p ∧ rc_count Q e o b ∧ Smaller Q e o b p

/-- Either sign of the gap fits below the prime. -/
theorem bgd_gap (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (ap : Smaller Q e o a p)
    (hb : rc_count Q e o b) (bp : Smaller Q e o b p) (bz : IntrinsicSum Q b z a) :
    ∃ k, Box Q e o z k ∧ Smaller Q e o k p := by
  have grp := an_group w
  obtain ⟨i,hi,bi|ai⟩ := rc_distance w hb ha
  · exact ⟨a,⟨i,hi,⟨b,hb,an_swap w bi⟩,.inl (grp.cancel bz bi am_refl)⟩,ap⟩
  exact ⟨b,⟨i,hi,⟨a,ha,an_swap w ai⟩,.inr (an_swap w (az_difference w bz
    (grp.reversible.toProbeSum.zero (ra_origin w) a).2 ai))⟩,bp⟩

theorem bgd_point (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : CountPrime Q e o p)
    (read : BGdCell Q e o f K L A B p m x y) : BUPoint Q e o A B x y := by
  obtain ⟨hx,hy,t,r,s,l,u,v,d,a,b,cell,⟨_,_,_,hit⟩,cube,ax,rs,lB,yy,
    hd,nd,du,dv,ha,ap,hb,bp⟩ := read
  obtain ⟨z,vz⟩ := (an_group w).reversible.onto v u
  have err : BUError Q e o A B x y z := ⟨r,s,l,u,v,cube,ax,rs,lB,yy,vz⟩
  obtain ⟨c,dz,_⟩ := am_total w (cd_axis w hd) z
  obtain ⟨k,box,small⟩ := bgd_gap w ha ap hb bp (ag_distrib w vz dv dz du)
  have zo := bgd_lift w hA hB hp cell ((bb_hit w kc lc).mp hit) err hd nd dz box small
  exact ⟨hx,hy,r,s,l,u,v,cube,ax,rs,lB,yy,(ag_rows w am_refl zo am_refl).mp vz⟩

/-- The same clearing works on every grid outside one finite omission. -/
theorem bgd_seen (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (pt : BUPoint Q e o A B x y) :
    BVOutside Q e o (fun p => ∀ m, am_mul Q e o p p m →
      BGdCell Q e o f K L A B p m x y) := by
  have seen := bv_seen w hA hB pt
  obtain ⟨hx,hy,r,s,l,u,v,cube,ax,rs,lB,yy,vo⟩ := pt
  obtain ⟨c,k,hc,nc,hk,cy⟩ := id hy
  obtain ⟨d,hd,cc⟩ := cd_mul w hc hc
  obtain ⟨a,kk,_⟩ := am_total w (am_star_axis w (whole_real w hk)) k
  have ha := whole_square w hk kk
  have dv := aq_quad w cy cy cc yy kk
  obtain ⟨j,hj,nj,cover⟩ := count_common_multiple w ha
  refine bv_map (bv_join w seen (bv_keep hj nj)) ?_
  rintro p hp ⟨atP,miss⟩ m pp
  have ap := (bds_bound w (.inl hp.1) ha).resolve_right (fun pa => miss (cover p hp.1 hp.2.1 pa))
  obtain ⟨t,cell,ht,nt,tm,hit⟩ := atP m pp
  exact ⟨hx,hy,t,r,s,l,u,v,d,a,a,cell,⟨ht,nt,tm,(bb_hit w kc lc).mpr hit⟩,
    cube,ax,rs,lB,yy,hd,aq_live w cc nc nc,
    am_move w dv am_refl ((rc_add_zero w am_refl).mp vo) am_refl,dv,ha,ap,ha,ap⟩

#print axioms BGdCell
#print axioms bgd_gap
#print axioms bgd_point
#print axioms bgd_seen
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

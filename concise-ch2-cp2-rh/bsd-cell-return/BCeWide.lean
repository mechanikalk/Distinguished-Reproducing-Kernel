import BCeBox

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

/-- The prime is chosen for an entire range of candidates. The first
    two comparisons handle reduction and collisions. The third handles
    the cubic difference after clearing. -/
def BCeWide (Q : X → X → Prop) (e o r p : X) : Prop :=
  Smaller Q e o r p ∧ ∃ q s j k t l,
    am_mul Q e o r r q ∧ am_mul Q e o r q s ∧ am_mul Q e o r s j ∧
    IntrinsicSum Q s j k ∧ IntrinsicSum Q k k t ∧ Smaller Q e o t p ∧
    IntrinsicSum Q q q l ∧ Smaller Q e o l p

theorem bce_after (w : rw_marked Q e o f M D P) (hr : rc_count Q e o r) :
    BVOutside Q e o (fun p => Smaller Q e o r p) := by
  obtain ⟨d,hd,nd,cover⟩ := count_common_multiple w hr
  exact ⟨d,hd,nd,fun p hp miss =>
    (bds_bound w (.inl hp.1) hr).resolve_right (fun pr => miss (cover p hp.1 hp.2.1 pr))⟩

theorem bce_wide (w : rw_marked Q e o f M D P) (hr : rc_count Q e o r) :
    BVOutside Q e o (fun p => BCeWide Q e o r p) := by
  obtain ⟨q,hq,rr⟩ := cd_mul w hr hr
  obtain ⟨s,hs,qs⟩ := cd_mul w hr hq
  obtain ⟨j,hj,sj⟩ := cd_mul w hr hs
  obtain ⟨k,jk⟩ := (an_group w).reversible.toProbeSum.total s j
  have hk := count_add w hs hj jk
  obtain ⟨t,kt⟩ := (an_group w).reversible.toProbeSum.total k k
  obtain ⟨l,qq⟩ := (an_group w).reversible.toProbeSum.total q q
  exact bv_map (bv_join w (bce_after w hr) (bv_join w (bce_after w (count_add w hk hk kt))
    (bce_after w (count_add w hq hq qq)))) (fun _ _ ok =>
      ⟨ok.1,q,s,j,k,t,l,rr,qs,sj,jk,kt,ok.2.1,qq,ok.2.2⟩)

theorem bce_seen (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (pp : am_mul Q e o p p m) (pair : BCeIn Q e o r x y) :
    ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ Within Q e o t m ∧ BVCell Q e o p x y t := by
  obtain ⟨d,a,b,hd,nd,dr,dx,dy,ar,br⟩ := pair
  have pd : ¬ CountDvd Q e o p d := fun hit =>
    read_no_back w wide.1 (within_trans w (divisor_within w hp.1 nd hit) dr)
  obtain ⟨u,hu,up,xu⟩ := bv_reduce w hp hd pd (be_integer w ar) dx
  obtain ⟨v,hv,vp,yv⟩ := bv_reduce w hp hd pd (be_integer w br) dy
  obtain ⟨t,ht,nt,tm,cell,_⟩ := (bq_grid w hp.1 hp.2.1 pp).2 u v hu hv up vp
  exact ⟨t,ht,nt,tm,u,v,cell,up,vp,xu,yv⟩

#print axioms BCeWide
#print axioms bce_after
#print axioms bce_wide
#print axioms bce_seen
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

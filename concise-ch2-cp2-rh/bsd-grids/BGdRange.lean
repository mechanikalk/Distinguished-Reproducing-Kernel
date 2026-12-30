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

/-- Both signs are allowed. A full interval from minus b through b
    fits strictly inside a single period. -/
def BGdRange (Q : X → X → Prop) (e o p x : X) : Prop :=
  ∃ b c, rc_count Q e o b ∧ Box Q e o x b ∧ IntrinsicSum Q b b c ∧ Smaller Q e o c p

theorem bgd_whole (w : rw_marked Q e o f M D P) (inside : BGdRange Q e o p x) :
    Whole Q e o x := by
  obtain ⟨_,_,_,⟨a,ha,_,xa|ax⟩,_⟩ := inside
  · exact .inl (count_move w ha (am_rev xa))
  exact .inr ⟨a,ha,ax⟩

theorem bgd_range (w : rw_marked Q e o f M D P) (hx : Whole Q e o x) :
    BVOutside Q e o (fun p => BGdRange Q e o p x) := by
  obtain ⟨b,hb,box⟩ : ∃ b, rc_count Q e o b ∧ Box Q e o x b := by
    rcases hx with hx|⟨b,hb,bx⟩
    · exact ⟨x,hx,x,hx,bo_inside w,.inl am_refl⟩
    exact ⟨b,hb,b,hb,bo_inside w,.inr bx⟩
  obtain ⟨c,bb⟩ := (an_group w).reversible.toProbeSum.total b b
  have hc := count_add w hb hb bb
  obtain ⟨k,hk,nk,cover⟩ := count_common_multiple w hc
  exact ⟨k,hk,nk,fun p hp miss => ⟨b,c,hb,box,bb,
    (bds_bound w (.inl hp.1) hc).resolve_right (fun pc => miss (cover p hp.1 hp.2.1 pc))⟩⟩

/-- The two witnesses can use different bounds. Use the larger
    of the two when reading their signed gap. -/
theorem bgd_equal (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : BGdRange Q e o p x) (hy : BGdRange Q e o p y) (same : BVAt Q e o p x y) :
    SameRow Q x y := by
  obtain ⟨a,b,ha,xa,aa,bp⟩ := hx
  obtain ⟨c,d,hc,yc,cc,dp⟩ := hy
  obtain ⟨z,yz,null⟩ := same
  have zo : SameRow Q z o := by
    obtain ⟨i,hi,ai|ci⟩ := rc_distance w ha hc
    · exact bgd_blank w hp (bq_box_diff w (be_extent w ⟨i,hi,ai⟩ xa) yc
        (an_swap w yz) cc) dp null
    exact bgd_blank w hp (bq_box_diff w xa (be_extent w ⟨i,hi,ci⟩ yc)
      (an_swap w yz) aa) bp null
  exact am_rev ((rc_add_zero w zo).mp yz)

#print axioms BGdRange
#print axioms bgd_whole
#print axioms bgd_range
#print axioms bgd_equal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

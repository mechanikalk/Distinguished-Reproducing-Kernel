import BSxSquare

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

/-- The term a times the first stride has the same leading
    reading as a times p times the earlier total. A single cutoff
    works for every multiplier covered by p, including negative a. -/
theorem bsx_shift (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (small : BCrSmall Q e o G)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ b, rc_count Q e o b ∧ ∀ c p d n a u r,
      ¬ SameRow Q c o → Within Q e o b c → CountPrime Q e o p → rc_count Q e o n →
      CountDivision Q e o p n c d → Whole Q e o a → Box Q e o a p →
      BKAt Q e o G n p u → am_mul Q e o a u r →
      ∃ x y z t, BOTotal Q e o G c x ∧ am_mul Q e o p x y ∧ am_mul Q e o a y z ∧
        IntrinsicSum Q r t z ∧ Whole Q e o z ∧ BEBox Q e o k e n t := by
  obtain ⟨b,hb,all⟩ := bor_error w data small hk nk
  refine ⟨b,hb,?_⟩
  intro c p d n a u r nc bc hp hn div ha cover obs au
  have hc := div.1
  obtain ⟨x,total⟩ := (bo_sum_data w (bo_sum_data w data)).1 c hc nc
  obtain ⟨y,px,_⟩ := am_total w (cd_axis w hp.1) x
  obtain ⟨z,ay,_⟩ := am_total w (am_star_axis w (whole_real w ha)) y
  have hy := whole_mul w (.inl hp.1) (bo_signed w (bo_sum_data w data) total) px
  obtain ⟨m,hm,cc⟩ := cd_mul w hc hc
  obtain ⟨j,hj,pm⟩ := cd_mul w hp.1 hm
  obtain ⟨v,g,uv,kv,bound⟩ :=
    all c p d n u x y m j hc nc bc hp.1 hp.2.1 hn div obs total px cc pm
  obtain ⟨t,av,_⟩ := am_total w (ad_axis w au) v
  obtain ⟨q,kt,_⟩ := am_total w (cd_axis w hk) t
  obtain ⟨l,_,pj⟩ := cd_mul w hp.1 hj
  obtain ⟨s,_,nn⟩ := cd_mul w hn hn
  obtain ⟨_,hd,_,i,pc,id'⟩ := div
  have ls := be_both w (count_mul w hp.1 hc pc) hn ⟨d,hd,id'⟩
    (am_compose w pc (packet_commute w pc cc pm) pj) nn
  exact ⟨x,y,z,t,total,px,ay,ag_distrib w uv au av ay,whole_mul w ha hy ay,
    q,s,s,kt,nn,am_one_left,
    be_extent w ls (bq_box_mul w cover bound (packet_commute w kv av kt) pj)⟩

#print axioms bsx_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

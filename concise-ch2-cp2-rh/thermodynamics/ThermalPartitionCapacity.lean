import ThermalPartitionSecant

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- The energy secant is also the sum of the products of the two
    form diagonals. Read the two unit terms directly on this sum. -/
theorem thermal_partition_capacity (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (first : ModeGeometry Q e o K L r s T x W p q A G N)
    (other : ModeGeometry Q e o K L r s S y z i j B H R)
    (pt : ro_positive Q e o T) (ps : ro_positive Q e o S)
    (pp : ro_positive Q e o p) (pq : ro_positive Q e o q)
    (sh : IntrinsicSum Q S h T) (ph : ro_positive Q e o h)
    (ta : am_mul Q e o T A U) (sb : am_mul Q e o S B V) (vg : IntrinsicSum Q V g U)
    (hh : IntrinsicSum Q h h k) (gk : IntrinsicSum Q g k J)
    (hj : am_mul Q e o h J t) :
    ∃ l u c b, am_mul Q e o x y l ∧ am_mul Q e o W z u ∧ IntrinsicSum Q l u c ∧
      ro_positive Q e o c ∧ am_mul Q e o h c J ∧ am_mul Q e o h h b ∧ am_mul Q e o b c t := by
  obtain ⟨_,_,_,_,_,_,_,D,_,_,_,_,_,_,_,_,_,_,_,_,_,pd,
    ⟨l,u,c,xy,wz,lu,rd⟩,ta',sb',⟨_,_,sh',hd,vg'⟩,_⟩ :=
    thermal_variation w kc lp two three first other pt ps.1 pp pq
  have eq := (an_group w).cancel sh' sh am_refl
  have vv := am_congr w sb' sb am_refl am_refl
  have uu := am_congr w ta' ta am_refl am_refl
  have same := (an_group w).cancel ((ag_rows w vv am_refl am_refl).mp vg') vg uu
  have hg := am_move w hd eq am_refl same
  have rh := ad_axis w hg
  obtain ⟨a,hr,_⟩ := am_total w rh r
  obtain ⟨m,hc,_⟩ := am_total w rh c
  have he := am_one_right w rh
  have ak := (an_group w).single (ag_distrib w two he he hr) hh
  have km := am_move w hr am_refl am_refl ak
  have mj := (an_group w).single (ag_distrib w rd km hg hc) (an_swap w gk)
  have cj := am_move w hc am_refl am_refl mj
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  obtain ⟨b,sq,_⟩ := am_total w (am_star_axis w (ro_self w ph.1)) h
  exact ⟨l,u,c,b,xy,wz,lu,ro_rise w pr.1 pd rd,cj,sq,am_compose w sq cj hj⟩

#print axioms thermal_partition_capacity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

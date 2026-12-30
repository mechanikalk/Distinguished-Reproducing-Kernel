import ThermalEntropyCut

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

/-- The change of the scaled excess has two decompositions.
    The first pays for the displacement at T, the second at S. -/
theorem thermal_change_parts (w : rw_marked Q e o f M D P)
    (sh : IntrinsicSum Q S h T) (bd : IntrinsicSum Q B d A)
    (ta : am_mul Q e o T A U) (sb : am_mul Q e o S B V) (vg : IntrinsicSum Q V g U)
    (hb : am_mul Q e o h B l) (ha : am_mul Q e o h A u) :
    ∃ i j, am_mul Q e o T d i ∧ am_mul Q e o S d j ∧
      IntrinsicSum Q i l g ∧ IntrinsicSum Q j u g := by
  obtain ⟨i,td,_⟩ := am_total w (ad_axis w ta) d
  obtain ⟨j,sd,_⟩ := am_total w (ad_axis w sb) d
  obtain ⟨x,tb,_⟩ := am_total w (ad_axis w ta) B
  obtain ⟨y,sa,_⟩ := am_total w (ad_axis w sb) A
  have vl := ad_right w (an_group w) sh sb hb tb
  have vj := ag_distrib w bd sb sd sa
  exact ⟨i,j,td,sd,az_difference w (ag_distrib w bd tb td ta) vg vl,
    an_swap w (az_difference w (ad_right w (an_group w) sh sa ha ta) vg vj)⟩

/-- The two errors of the direct interval are themselves
    measurements. They are the step times the quadrance sum
    and the same step times the sum of squared radii. -/
theorem thermal_change_errors (w : rw_marked Q e o f M D P)
    (sh : IntrinsicSum Q S h T) (ph : ro_positive Q e o h)
    (pa : ro_positive Q e o a) (pb : ro_positive Q e o b)
    (sa : am_mul Q e o S a l) (tb : am_mul Q e o T b u)
    (td : am_mul Q e o T d i) (sd : am_mul Q e o S d j)
    (il : IntrinsicSum Q i l g) (ju : IntrinsicSum Q j u g)
    (da : IntrinsicSum Q d a x) (db : IntrinsicSum Q d b y) :
    ∃ p q m n, am_mul Q e o T x p ∧ am_mul Q e o S y q ∧
      am_mul Q e o h a m ∧ am_mul Q e o h b n ∧ IntrinsicSum Q g m p ∧
      IntrinsicSum Q q n g ∧ ro_less Q e o q g ∧ ro_less Q e o g p := by
  have ah := am_star_axis w (ro_self w ph.1)
  obtain ⟨p,tx,_⟩ := am_total w (ad_axis w td) x
  obtain ⟨q,sy,_⟩ := am_total w (ad_axis w sd) y
  obtain ⟨m,ha,_⟩ := am_total w ah a
  obtain ⟨n,hb,_⟩ := am_total w ah b
  obtain ⟨v,ta,_⟩ := am_total w (ad_axis w td) a
  obtain ⟨z,sb,_⟩ := am_total w (ad_axis w sd) b
  have gm := thermal_regroup w il (ad_right w (an_group w) sh sa ha ta) (ag_distrib w da td ta tx)
  have qn := thermal_regroup w (ag_distrib w db sd sb sy) (ad_right w (an_group w) sh sb hb tb) ju
  exact ⟨p,q,m,n,tx,sy,ha,hb,gm,qn,⟨n,ro_times w ph pb hb,qn⟩,m,ro_times w ph pa ha,gm⟩

#print axioms thermal_change_parts
#print axioms thermal_change_errors
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

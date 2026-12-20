import ThermalWindowScale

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

variable {P₁ P₂ R₁ R₂ S₁ S₂ : X → Prop}

/-- Count two ordered observations in each of three ranges.
    A common denominator before pairing gives a common denominator
    after pairing, with no independence or probability law. -/
theorem thermal_window_join (w : rw_marked Q e o f M D P)
    (first : RankRange Q e o P₁ a) (middle : RankRange Q e o R₁ b)
    (last : RankRange Q e o S₁ c) (ah : am_mul Q e o a h b) (ay : am_mul Q e o a Y c)
    (other : RankRange Q e o P₂ i) (whole : RankRange Q e o R₂ j)
    (gap : RankRange Q e o S₂ k) (ix : am_mul Q e o i x j) (iz : am_mul Q e o i Z k)
    (hx : am_mul Q e o h x N) (yz : am_mul Q e o Y Z A) :
    ∃ d g l, RankRange Q e o (RankPair Q e o P₁ P₂) d ∧
      RankRange Q e o (RankPair Q e o R₁ R₂) g ∧
      RankRange Q e o (RankPair Q e o S₁ S₂) l ∧
      am_mul Q e o d N g ∧ am_mul Q e o d A l := by
  obtain ⟨d,ai,_⟩ := am_total w (ad_axis w ah) i
  obtain ⟨g,bj,_⟩ := am_total w (am_star_axis w (rc_self w middle.1)) j
  obtain ⟨l,ck,_⟩ := am_total w (am_star_axis w (rc_self w last.1)) k
  exact ⟨d,g,l,(thermal_range_pair w first other ai).2.2,
    (thermal_range_pair w middle whole bj).2.2,(thermal_range_pair w last gap ck).2.2,
    aq_quad w ah ix ai hx bj,aq_quad w ay iz ai yz ck⟩

/-- The two spread windows of a mode give the denominator. The
    unit window and the gap window are each paired with themselves. -/
theorem thermal_window_mode (w : rw_marked Q e o f M D P)
    (vu : IntrinsicSum Q v u e) (pu : ro_positive Q e o u)
    (cg : rc_count Q e o g) (ug : am_mul Q e o u g e)
    (left : RadialCell Q e o h q m) (right : RadialCell Q e o H a n)
    (rq : SpanReach Q e o v q) (ra : SpanReach Q e o v a)
    (ps : ro_positive Q e o s) (pr : ro_positive Q e o r)
    (pd : ro_positive Q e o d) (sd : am_mul Q e o s d q) (rd : am_mul Q e o r d a)
    (reach : SpanReach Q e o v d)
    (sy : am_mul Q e o s Y m) (rb : am_mul Q e o r B n)
    (hh : am_mul Q e o h H N) (yb : am_mul Q e o Y B Z) :
    ∃ t z D W J, IntrinsicSum Q q t e ∧ IntrinsicSum Q a z e ∧
      SpanReach Q e o v t ∧ SpanReach Q e o v z ∧
      RankRange Q e o (RankPair Q e o (WindowRank Q e o v u t) (WindowRank Q e o v u z)) D ∧
      RankRange Q e o (RankPair Q e o (WindowRank Q e o v u e) (WindowRank Q e o v u e)) W ∧
      RankRange Q e o (RankPair Q e o (WindowRank Q e o v u d) (WindowRank Q e o v u d)) J ∧
      am_mul Q e o D N W ∧ am_mul Q e o D Z J := by
  obtain ⟨_,k,ck,uk⟩ := (thermal_span_rank w vu pu).mp reach
  have pk : ro_positive Q e o k :=
    ⟨roc_nonnegative w ck,fun ko => pd.2 ((am_zero w uk).mpr (.inr ko))⟩
  obtain ⟨t,b,qt,rt,start,bh,by'⟩ := thermal_window_channel w vu pu cg ug left rq ps sy pd uk sd
  obtain ⟨z,c,az,rz,stop,ch,cb⟩ := thermal_window_channel w vu pu cg ug right ra pr rb pd uk rd
  have pg := inverse_positive w pu ug
  have re := (thermal_span_rank w vu pu).mpr ⟨thermal_le_same w am_refl,g,cg,ug⟩
  have full : RankRange Q e o (WindowRank Q e o v u e) g :=
    ⟨cg,pg,fun _ => thermal_window_rank w vu pu re cg ug⟩
  have small : RankRange Q e o (WindowRank Q e o v u d) k :=
    ⟨ck,pk,fun _ => thermal_window_rank w vu pu reach ck uk⟩
  obtain ⟨D,W,J,info⟩ := thermal_window_join w start full small bh by' stop full small ch cb hh yb
  exact ⟨t,z,D,W,J,qt,az,rt,rz,info⟩

#print axioms thermal_window_join
#print axioms thermal_window_mode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import ThermalWindowFactor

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

/-- At the least resolution the numerator for the two channel
    totals counts the square of the peak radius reading. The
    numerator for the form product is the square of the ordered
    projection census. -/
theorem thermal_window_minimum (w : rw_marked Q e o f M D P)
    (cm : rc_count Q e o m) (pm : ro_positive Q e o m) (um : am_mul Q e o u m d)
    (vu : IntrinsicSum Q v u e) (pu : ro_positive Q e o u)
    (cg : rc_count Q e o g) (ug : am_mul Q e o u g e) (gg : am_mul Q e o g g R)
    (endpt : SpanReach Q e o v e) (rd : SpanReach Q e o v d) (ru : SpanReach Q e o v u)
    (full : WindowBox Q e o v u e e e e W) (gap : WindowBox Q e o v u d d u u J) :
    am_mul Q e o R R W ∧ am_mul Q e o m m J := by
  have pg := inverse_positive w pu ug
  obtain ⟨_,gg',jj⟩ := thermal_window_square w vu pu endpt endpt cg pg ug cg pg ug full
  obtain ⟨_,me,ii⟩ := thermal_window_square w vu pu rd ru cm pm um (count_one w) (ro_unit w)
    (am_one_right w (ad_axis w ug)) gap
  have eq := am_congr w gg' gg am_refl am_refl
  have eq' := am_congr w me (am_one_right w (am_star_axis w (rc_self w cm))) am_refl am_refl
  exact ⟨am_move w jj eq eq am_refl,am_move w ii eq' eq' am_refl⟩

theorem thermal_window_increase (w : rw_marked Q e o f M D P)
    (cm : rc_count Q e o m) (pm : ro_positive Q e o m) (um : am_mul Q e o u m d)
    (pu : ro_positive Q e o u) (mm : am_mul Q e o m m J)
    (pz : ro_positive Q e o Z) (pD : ro_positive Q e o A) (pw : ro_positive Q e o W)
    (dn : am_mul Q e o A N W) (dz : am_mul Q e o A Z J)
    (vz : IntrinsicSum Q v z e) (ps : ro_positive Q e o z)
    (rd : SpanReach Q e o v d) (ru : SpanReach Q e o v u)
    (box : WindowBox Q e o v z d d u u Y)
    (bn : am_mul Q e o b N x) (bz : am_mul Q e o b Z Y) :
    ∃ k l t, RankRange Q e o (WindowRank Q e o v z u) k ∧
      am_mul Q e o z k u ∧ am_mul Q e o k k l ∧ am_mul Q e o l l t ∧
      am_mul Q e o t A b ∧ am_mul Q e o t W x ∧ am_mul Q e o t J Y ∧
      ((SameRow Q z u ∧ SameRow Q b A ∧ SameRow Q x W ∧ SameRow Q Y J) ∨
       (ro_less Q e o z u ∧ ro_less Q e o A b ∧ ro_less Q e o W x ∧ ro_less Q e o J Y)) := by
  obtain ⟨k,l,t,win,zk,kk,ll,tj⟩ := thermal_window_factor w cm pm um pu mm vz ps rd ru box
  obtain ⟨td,tw⟩ := thermal_window_transfer w pz dn dz bn bz tj
  refine ⟨k,l,t,win,zk,kk,ll,td,tw,tj,?_⟩
  rcases thermal_window_size w ps win.1 win.2.1 zk kk ll with ⟨zu,te⟩|⟨lt,_,up⟩
  · exact .inl ⟨zu,am_congr w td am_one_left te am_refl,
      am_congr w tw am_one_left te am_refl,am_congr w tj am_one_left te am_refl⟩
  exact .inr ⟨lt,up _ _ pD td,up _ _ pw tw,up _ _ (ro_times w pm pm mm) tj⟩

#print axioms thermal_window_minimum
#print axioms thermal_window_increase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

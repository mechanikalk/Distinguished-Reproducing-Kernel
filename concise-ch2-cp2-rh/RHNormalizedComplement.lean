import RHPencil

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

variable {ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop}
variable {A' B' C' E' F' G' : X × X × X} {a' b' c' d' i' j' k' l' : X}

/-- A common scalar j applied to the signed join pole. No bracket
    identity or normalization law is part of this construction. -/
def ScaledPole (Q : X → X → Prop) (e o f : X) (sign : Bool) (j : X)
    (E : X × X × X) (p : X) (A : X × X × X) (x : X) (U : X × X × X) (u : X) : Prop :=
  ∃ T t, hp_polar Q e o f sign E p A x T t ∧ hp_smul Q e o j T U ∧ am_mul Q e o j t u

theorem scaled_pole_total (w : rw_marked Q e o f M D P) (sign : Bool)
    (rj : Aligned Q e j) (ep : hp_coords Q e o f E p) (ax : hp_coords Q e o f A x) :
    ∃ U u, ScaledPole Q e o f sign j E p A x U u := by
  obtain ⟨T,t,pol⟩ := hp_polar_total w sign ep ax
  obtain ⟨U,ju⟩ := hp_smul_total w rj T
  obtain ⟨u,jt,_⟩ := am_total w rj t
  exact ⟨U,u,T,t,pol,ju,jt⟩

/-- If λ is the value of the alternating volume at the unit frame
    and D=h(E,E), the same j=1/(λD) works for every point. -/
theorem normalized_eval (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (law : AlternatingVolume Q e o ν) (unit : ν (e,o,o) (o,e,o) (o,o,e) l)
    (pp : hs_pair Q e o sign E.1 p E.1 p d) (pa : hs_pair Q e o sign E.1 p A.1 x o)
    (ld : am_mul Q e o l d n) (nj : am_mul Q e o n j e)
    (sc : ScaledPole Q e o f sign j E p A x U u) (yz : hp_coords Q e o f Y z) :
    ν E Y U i ↔ hs_pair Q e o sign Y.1 z A.1 x i := by
  obtain ⟨T,t,pol,ju,jt⟩ := sc
  obtain ⟨k,_,uk,scale⟩ := volume_classification w pin law
  have eq := (uk l).mp unit
  subst k
  obtain ⟨b,ya⟩ := hs_total w sign yz.1.1 pol.2.1.1.1 z x
  obtain ⟨c,db,_⟩ := am_total w (hs_axis w pp) b
  have base := complement_eval w pol pp pa yz ya db
  obtain ⟨v,jc,_⟩ := am_total w (ad_axis w jt) c
  have out := (det_volume w).2.2.2.2.1 base ju jc
  obtain ⟨a,lc,_⟩ := am_total w (ad_axis w ld) c
  obtain ⟨m,ja,_⟩ := am_total w (ad_axis w jt) a
  have mb := am_congr w (am_compose w (am_reverse w nj) (am_compose w ld db lc) ja)
    am_one_left am_refl am_refl
  obtain ⟨_,lv,_⟩ := am_total w (ad_axis w ld) v
  have vb := am_move w lv am_refl am_refl (am_trans (az_actions w (ap_star_add w) jc lv lc ja) mb)
  have reading := (scale E Y U v b out).mpr vb
  constructor
  · intro actual
    have eq : i = b := pin (rw_exact pin (hs_axis w ya)) (law.2.1 actual reading)
    subst i
    exact ya
  intro h
  have eq : i = b := pin (rw_exact pin (hs_axis w ya)) (hs_unique w h ya)
  subst i
  exact reading

theorem normalized_span (w : rw_marked Q e o f M D P)
    (pp : hs_pair Q e o sign E.1 p E.1 p d) (nd : ¬ SameRow Q d o)
    (pa : hs_pair Q e o sign E.1 p A.1 x o) (na : ¬ hp_same Q A (o,o,o))
    (nj : am_mul Q e o n j e) (sc : ScaledPole Q e o f sign j E p A x U u) :
    hp_coords Q e o f U u ∧ ¬ hp_same Q U (o,o,o) ∧
      ∀ c z, (hs_pair Q e o sign c z E.1 p o ∧ hs_pair Q e o sign c z A.1 x o) ↔
        ∃ b, hs_smul Q e o b (U.1,u) (c,z) := by
  obtain ⟨T,t,pol,ju,jt⟩ := sc
  have live := complement_live w pol pp nd pa na
  have non := fun z => am_one_live w ((am_zero w nj).mpr (.inr z))
  have undo {i k : X} (mul : am_mul Q e o j i k) : am_mul Q e o n k i := by
    obtain ⟨_,nk,_⟩ := am_total w (ad_axis w nj) k
    exact am_move w nk am_refl am_refl (am_rev (am_assoc w nj mul am_one_left nk))
  refine ⟨hp_coords_scale w pol.2.2.1 ju jt,fun dead => live
    ⟨((am_zero w ju.1).mp dead.1).resolve_left non,
     ((am_zero w ju.2.1).mp dead.2.1).resolve_left non,
     ((am_zero w ju.2.2).mp dead.2.2).resolve_left non⟩,?_⟩
  intro c z
  refine ((join_pole w pol).2.2.2 live c z).trans ?_
  constructor
  · rintro ⟨a,ac,az⟩
    obtain ⟨b,an,_⟩ := am_total w (ad_axis w ac) n
    exact ⟨b,am_compose w an (undo ju.1) ac,am_compose w an (undo jt) az⟩
  rintro ⟨b,bc,bz⟩
  obtain ⟨a,bj,_⟩ := am_total w (ad_axis w bc) j
  exact ⟨a,am_compose w bj ju.1 bc,am_compose w bj jt bz⟩

/-- κ times the adjoint of the bracket, with κ star(λ) = j.
    The coefficient depends only on the pole and the bracket. -/
theorem normalized_bracket (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (law : AlternatingVolume Q e o ν) (unit : ν (e,o,o) (o,e,o) (o,o,e) l)
    (pp : hs_pair Q e o sign E.1 p E.1 p d) (pb : hs_pair Q e o sign E.1 p B.1 y o)
    (ld : am_mul Q e o l d n) (nj : am_mul Q e o n j e)
    (lm : am_star Q e o l m) (km : am_mul Q e o k m j)
    (left : ScaledPole Q e o f sign j E p A x U u) (right : ScaledPole Q e o f sign j E p B y V v)
    (vol : ν E A B a) (ab : am_star Q e o a b) (kb : am_mul Q e o k b r) :
    ν E U V r := by
  obtain ⟨T,t,pol,ju,jt⟩ := left
  obtain ⟨_,_,second,_⟩ := id right
  obtain ⟨val,_,atUnit,scale⟩ := volume_classification w pin law
  have vl := (atUnit l).mp unit
  subst val
  obtain ⟨i,det⟩ := hp_det_total w pol.1.1 pol.2.1.1 second.2.1.1
  obtain ⟨g,_,ig,_⟩ := am_star_total w (hp_det_axis w det)
  have la := (scale _ _ _ _ _ det).mp vol
  obtain ⟨_,mg,_⟩ := am_total w (am_star_axis w (am_star_rev w lm)) g
  have mb := am_move w mg am_refl am_refl (am_star_congr w (ac_star_product w lm ig la mg) ab am_refl)
  have h := hs_swap w ((pole_eval_iff w pol second.2.1).mp det) ig
  exact (normalized_eval w pin law unit pp pb ld nj right (hp_coords_scale w pol.2.2.1 ju jt)).mpr
    (hs_first w h ju.1 jt (am_compose w km mb kb))

#print axioms ScaledPole
#print axioms scaled_pole_total
#print axioms normalized_eval
#print axioms normalized_span
#print axioms normalized_bracket
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

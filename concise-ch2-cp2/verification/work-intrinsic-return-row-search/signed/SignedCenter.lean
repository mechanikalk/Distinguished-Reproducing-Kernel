import SignedGroupReflection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- The central action carries every point into its own line, since
    every symmetry fixing the input has to fix its image. -/
theorem hs_central_ray (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (c : hs_central K R) (xy : R x y) : ∃ a, am_mul Q e o a x y := by
  apply (hs_group_line w first second x y).mp
  intro T g xx
  obtain ⟨v,yv⟩ := g.total y
  have xv := (c.2 T g xx yv).mp xy
  have vy := (hs_action_linear w first second c.1).2.1 xv xy
  exact g.respects am_refl ((hs_point_rows w first second v y).2.mp vy) yv

/-- Compare x, the unit and their sum. For x perpendicular to the
    unit, the first coordinate identifies the scalar on the sum. -/
theorem hs_central_perp (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (c : hs_central K R) (ek : R e k) (rk : Aligned Q e k)
    (xy : R x y) (xe : ap_value Q e o x e o) : am_mul Q e o k x y := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  obtain ⟨a,ax⟩ := hs_central_ray w first second c xy
  have ye := ap_linear w xe ax (am_zero_right w (ad_axis w ax))
  obtain ⟨z,ex⟩ := g.reversible.toProbeSum.total e x
  obtain ⟨v,zv⟩ := c.1.total z
  have ky := (hs_action_linear w first second c.1).2.2.1 ek xy zv ex
  obtain ⟨t,tz⟩ := hs_central_ray w first second c zv
  have ze := ap_add w (ap_scalar w am_unit) xe ex (zero e).2
  have tk := ap_unique w (ap_linear w ze tz (am_one_right w (ad_axis w tz)))
    (ap_add w (ap_scalar w rk) ye ky (zero k).2)
  obtain ⟨_,kx,_⟩ := am_total w rk x
  have ku := ag_distrib w ex (am_one_right w rk) kx (am_move w tz tk am_refl am_refl)
  exact am_move w kx am_refl am_refl (g.cancel ku ky am_refl)

/-- Determine the entire action from the image of the unit. Split an
    arbitrary input into the unit direction and its perpendicular. -/
theorem hs_central_scalar (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (c : hs_central K R) (ek : R e k) :
    Aligned Q e k ∧ ∀ x y, R x y ↔ am_mul Q e o k x y := by
  obtain ⟨a,ae⟩ := hs_central_ray w first second c ek
  have rk := am_closed w ae am_unit
  obtain ⟨_,_,add,mul⟩ := hs_action_linear w first second c.1
  have forward {x y : X} (xy : R x y) : am_mul Q e o k x y := by
    obtain ⟨b,p,v,bp,pv,ve⟩ := hs_ray_split w e x
    obtain ⟨u,pu⟩ := c.1.total p
    obtain ⟨t,vt⟩ := c.1.total v
    have bu := mul ek pu bp
    have bp' := am_congr w (am_one_right w (ad_axis w bp)) bp am_refl am_refl
    have kp := am_move w (aq_comm w bu rk) am_refl bp' am_refl
    have kv := hs_central_perp w first second c ek rk vt ve
    obtain ⟨_,kx,_⟩ := am_total w rk x
    have eq := (an_group w).single (ag_distrib w pv kp kv kx) (add pu vt xy pv)
    exact am_move w kx am_refl am_refl eq
  refine ⟨rk,fun x y => ⟨forward,?_⟩⟩
  intro m
  obtain ⟨u,xu⟩ := c.1.total x
  have uy := am_congr w (forward xu) m am_refl am_refl
  exact c.1.respects am_refl ((hs_point_rows w first second u y).2.mp uy) xu

/-- Every phase acts centrally, including on rows with several names. -/
theorem hs_phase_central (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (km : am_star Q e o k m) (unit : am_mul Q e o k m e)
    (graph : ∀ x y, R x y ↔ am_mul Q e o k x y) : hs_central K R := by
  have rk := ad_axis w unit
  constructor
  · refine hs_pair_to_action w first second ?_ ?_ ?_
    · intro x
      obtain ⟨y,xy,_⟩ := am_total w rk x
      exact ⟨y,(graph x y).mpr xy⟩
    · intro x y z xy yz
      exact (graph x z).mpr (am_move w ((graph x y).mp xy) am_refl am_refl yz)
    intro x y u v a xu yv xy
    obtain ⟨b,ka,_⟩ := am_total w rk a
    obtain ⟨_,mb,_⟩ := am_total w (am_star_axis w (am_star_rev w km)) b
    have eq := am_congr w (am_compose w (am_reverse w unit) ka mb) am_one_left am_refl am_refl
    exact aq_second w (ap_linear w xy ((graph x u).mp xu) ka) km ((graph y v).mp yv)
      (am_move w mb am_refl am_refl eq)
  intro T h x y u v xu yv
  have ux : Reverse T u x := xu
  have vy : Reverse T v y := yv
  exact (graph x y).trans (Iff.trans
    ⟨(hs_action_linear w first second h).2.2.2 xu yv,
      (hs_action_linear w first second (hs_action_reverse h)).2.2.2 ux vy⟩ (graph u v).symm)

theorem hs_center_iff (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (R : X → X → Prop) :
    hs_central K R ↔ ∃ k m, am_star Q e o k m ∧ am_mul Q e o k m e ∧
      ∀ x y, R x y ↔ am_mul Q e o k x y := by
  constructor
  · intro c
    obtain ⟨k,ek⟩ := c.1.total e
    obtain ⟨rk,graph⟩ := hs_central_scalar w first second c ek
    obtain ⟨m,_,km,_⟩ := am_star_total w rk
    obtain ⟨_,unit,_⟩ := am_total w rk m
    have kk := (hs_action_linear w first second c.1).1 ek ek (ap_scalar w am_unit)
    have eq := ap_unique w (hs_pair_product w (am_star_rev w km) unit) kk
    exact ⟨k,m,km,am_move w unit am_refl am_refl eq,graph⟩
  rintro ⟨k,m,km,unit,graph⟩
  exact hs_phase_central w first second km unit graph

#print axioms hs_central_ray
#print axioms hs_central_perp
#print axioms hs_central_scalar
#print axioms hs_phase_central
#print axioms hs_center_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

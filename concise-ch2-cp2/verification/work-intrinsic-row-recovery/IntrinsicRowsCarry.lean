import IntrinsicRowsCarryBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e x y z t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {Y : Type} {G : X → Y → Prop} {R : Y → Y → Prop}
variable {a u v w a' b : Y} {q : X}

theorem ir_carry_exists (d : Bridge Q R G) {H : X → Prop} {J : Y → Prop}
    (t : ∀ {x u}, G x u → (H x ↔ J u)) : (∃ x, H x) ↔ ∃ u, J u := by
  constructor
  · rintro ⟨x,v⟩
    obtain ⟨u,h⟩ := d.left x
    exact ⟨u,(t h).mp v⟩
  · rintro ⟨u,v⟩
    obtain ⟨x,h⟩ := d.right u
    exact ⟨x,(t h).mpr v⟩

theorem ir_carry_all (d : Bridge Q R G) {H : X → Prop} {J : Y → Prop}
    (t : ∀ {x u}, G x u → (H x ↔ J u)) : (∀ x, H x) ↔ ∀ u, J u := by
  constructor
  · intro a' u
    obtain ⟨x,h⟩ := d.right u
    exact (t h).mp (a' x)
  · intro a' x
    obtain ⟨u,h⟩ := d.left x
    exact (t h).mpr (a' u)

theorem ir_carry_push_anchor (d : Bridge Q R G) (m : G e a) (h : Anchor Q e) : Anchor R a := by
  obtain ⟨a',b,v,r,l,k⟩ := h
  obtain ⟨u,t⟩ := d.left a'
  obtain ⟨w,x,_,z⟩ := d.ray m r
  exact ⟨u,w,(d.origin t).mp v,z,ir_carry_push_sum d x m t l,(d.edge x m).mp k⟩

theorem ir_carry_anchor (d : Bridge Q R G) (m : G e a) : Anchor Q e ↔ Anchor R a :=
  ⟨ir_carry_push_anchor d m,ir_carry_push_anchor d.flip m⟩

variable (p : DistinctAxis Q e) (s : DistinctAxis R a) (d : Bridge Q R G) (m : G e a)
include p s d m

theorem ir_carry_opposite (dx : G x u) (dy : G y v) :
    Projective.opposite Q e x y ↔ Projective.opposite R a u v :=
  ir_carry_exists d fun h => and_congr (d.origin h) (ir_carry_plus p s d m dx dy h)

theorem ir_carry_unit (dx : G x u) : x=e ↔ u=a := by
  constructor
  · rintro rfl
    exact s (.inl rfl) (d.same_row dx m)
  rintro rfl
  exact p (.inl rfl) (d.flip.same_row dx m)

theorem ir_carry_power (n : Nat) (dx : G x u) (dz : G z w) :
    Projective.power Q e x n z ↔ Projective.power R a u n w := by
  induction n generalizing z w with
  | zero => exact and_congr (ir_carry_radial p s d m dx) (ir_carry_unit p s d m dz)
  | succ n ih =>
    change (∃ y, Projective.power Q e x n y ∧ Projective.times Q e y x z) ↔
      ∃ v, Projective.power R a u n v ∧ Projective.times R a v u w
    exact ir_carry_exists d fun dy => and_congr (ih dy) (ir_carry_times p s d m dy dx dz)

theorem ir_carry_star (dx : G x u) (dy : G y v) :
    Projective.star Q e x y ↔ Projective.star R a u v := by
  apply and_congr (ir_carry_radial p s d m dx)
  apply and_congr (ir_carry_radial p s d m dy)
  have transfer {a' b c r : Prop} (i : a' ↔ b) (j : c ↔ r) : (a' → c) ↔ (b → r) :=
    ⟨fun h x => j.mp (h (i.mpr x)),fun h x => j.mpr (h (i.mp x))⟩
  have change {a' b c r : Prop} (i : a' ↔ b) (j : c ↔ r) : (a' ↔ c) ↔ (b ↔ r) :=
    ⟨fun h => i.symm.trans (h.trans j),fun h => i.trans (h.trans j.symm)⟩
  refine ir_carry_all d fun dw => transfer (ir_carry_radial p s d m dw) ?_
  refine change (d.edge dw dx) (ir_carry_exists d fun dc =>
    and_congr (ir_carry_times p s d m dw dy dc) ?_)
  exact ir_carry_exists d fun dh => and_congr (d.origin dh) (ir_carry_plus p s d m m dc dh)

theorem ir_carry_form (sign : Bool) :
    ir_carry G (Projective.form Q e sign) (Projective.form R a sign) := by
  intro x y z u v w dx dy dz
  refine ir_carry_exists d fun da => and_congr (ir_carry_pairing p s d m dx dy da) ?_
  cases sign
  · exact ir_carry_plus p s d m da dz m
  · exact ir_carry_plus p s d m m da dz

theorem ir_carry_cube (dx : G x u) (dy : G y v) : Seed.Cube Q e x y ↔ Seed.Cube R a u v :=
  ir_carry_exists d fun dk => and_congr (ir_carry_times p s d m dx dx dk)
    (ir_carry_times p s d m dk dx dy)

theorem ir_carry_kernel (sign : Bool) :
    ir_carry G (Projective.kernel Q e sign) (Projective.kernel R a sign) := by
  intro x y z u v w dx dy dz
  refine ir_carry_exists d fun da => and_congr (ir_carry_form p s d m sign dx dy da) ?_
  cases sign
  · exact ir_carry_exists d fun dr => and_congr (ir_carry_power p s d m 3 da dr)
      (or_congr (and_congr (d.origin dr) (d.origin dz)) (ir_carry_inverse p s d m dr dz))
  · exact ir_carry_power p s d m 3 da dz

theorem ir_carry_dual (sign : Bool) : ir_carry G (Dual Q e sign) (Dual R a sign) := by
  intro x y z u v w dx dy dz
  refine ir_carry_exists d fun da => and_congr (ir_carry_form p s d m sign dx dy da) ?_
  cases sign
  · exact ir_carry_exists d fun dr => and_congr (ir_carry_cube p s d m da dr)
      (or_congr (and_congr (d.origin dr) (d.origin dz)) (ir_carry_times p s d m dr dz m))
  · exact ir_carry_cube p s d m da dz

theorem ir_carry_denom (sign : Bool) :
    ir_carry G (Projective.denom Q e sign) (Projective.denom R a sign) := by
  intro x y z u v w dx dy dz
  have a' : ir_carry G (Projective.form Q e sign) (Projective.form R a sign) := ir_carry_form p s d m sign
  exact ir_carry_exists d fun da => and_congr (a' dx dx da)
    (ir_carry_exists d fun db => and_congr (a' dy dy db) (ir_carry_times p s d m da db dz))

theorem ir_carry_domain (sign : Bool) (dx : G x u) (dy : G y v) :
    Projective.domain Q e sign x y ↔ Projective.domain R a sign u v :=
  ir_carry_exists d fun dv => and_congr (ir_carry_denom p s d m sign dx dy dv)
    (not_congr (d.origin dv))

theorem ir_carry_metric (sign : Bool) (dx : G x u) (dy : G y v) (dq : G q a') (dt : G t b) :
    Projective.metric Q e sign x y q t ↔ Projective.metric R a sign u v a' b := by
  refine ir_carry_exists d fun dz => and_congr (ir_carry_denom p s d m sign dx dy dz) ?_
  refine ir_carry_exists d fun dr => and_congr (ir_carry_times p s d m dz dr m) ?_
  refine ir_carry_exists d fun da => and_congr (ir_carry_form p s d m sign dx dy da) ?_
  refine ir_carry_exists d fun db => and_congr (ir_carry_star p s d m da db) ?_
  exact ir_carry_exists d fun dc => and_congr (ir_carry_times p s d m da db dc)
    (and_congr (ir_carry_times p s d m dc dr dt) (ir_carry_plus p s d m dt dq m))

theorem ir_carry_quadrance (sign : Bool) :
    ir_carry G (Projective.quadrance Q e sign) (Projective.quadrance R a sign) :=
  fun dx dy dq => ir_carry_exists d fun dt => ir_carry_metric p s d m sign dx dy dq dt

theorem ir_carry_spread (sign : Bool) :
    ir_carry G (Projective.spread Q e sign) (Projective.spread R a sign) :=
  fun dx dy dt => ir_carry_exists d fun dq => ir_carry_metric p s d m sign dx dy dq dt

#print axioms ir_carry_exists
#print axioms ir_carry_all
#print axioms ir_carry_push_anchor
#print axioms ir_carry_anchor
#print axioms ir_carry_opposite
#print axioms ir_carry_unit
#print axioms ir_carry_power
#print axioms ir_carry_star
#print axioms ir_carry_form
#print axioms ir_carry_cube
#print axioms ir_carry_kernel
#print axioms ir_carry_dual
#print axioms ir_carry_denom
#print axioms ir_carry_domain
#print axioms ir_carry_metric
#print axioms ir_carry_quadrance
#print axioms ir_carry_spread
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint


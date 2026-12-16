import ReturnEntryDatum

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- A positive reading on a turned direction is decidable before
using any reverse displacement or any common contact turn. -/
theorem rcl_detect (sym : ∀ x y, Q x y → Q y x)
    (step : pmx_step Q e o M) (q : sx_quiet Q e f)
    (b : Bridge Q Q D) (fe : D f e) (u : X) :
    (∃ t, Radial Q f t ∧ Q u t) ∨ sx_quiet Q f u := by
  obtain ⟨w,uw⟩ := b.left u
  rcases pmx_decide sym step q w with ⟨a,ra,wa⟩|off
  · obtain ⟨t,ta,_,rt⟩ := b.flip.ray fe ra
    exact .inl ⟨t,rt,(b.edge uw ta).mpr wa⟩
  right
  intro t rt hit
  obtain ⟨a,ta,_,ra⟩ := b.ray fe rt
  exact off a ra ((b.edge uw ta).mp hit)

/-- Under the existing frame, the only contact whose shifted
transverse reading is empty is the radial contact. -/
theorem rcl_pin (base : cpx_base Q e o M) (step : pmx_step Q e o M)
    (q : sx_quiet Q e f) (d : pmv_turn Q D f e) (r : pmv_keep Q e o D)
    (turn : ∀ x u, M x u → Q x e → ∃ a V, pmv_turn Q V x a ∧ Aligned Q e a ∧
      (sx_quiet Q f u → ∀ y v, M y v → Q y e → sx_quiet Q f v →
        ∃ b, pmv_turn Q V y b ∧ Aligned Q e b))
    (xu : M x u) (xe : Q x e) (fu : sx_quiet Q f u) :
    Radial Q e x := by
  obtain ⟨zero,ne,axis,k,rk,ek⟩ := ent_facts base
  have nf := pmv_live d (pmx_live base.1 step)
  have up : ∀ V a b, pmv_turn Q V a b → Bridge Q Q V :=
    fun _ _ _ => pmv_bridge base.1 (pmv_axis r) (ge_off base.1 nf q)
  have back := lc_transverse base.1 axis zero q (up _ _ _ d) d.1
  have ke := base.1 _ _ ek
  obtain ⟨⟨_,_,p,h⟩,_⟩ := (axis k rk).resolve_left (fun eq => zero e (eq ▸ ke))
  have fk := oc_quiet base.1 p h back
  obtain ⟨v,kv⟩ := step.1.1 k
  have silent : sx_quiet Q f v := by
    have same := step.1.2.2 nf kv step.2.1
      (fun w rw => ⟨fun a => (fk w rw a).elim,fun a => (zero w a).elim⟩)
    exact fun w rw hit => back w rw ((same w rw).mp hit)
  obtain ⟨a,V,g,ea,s⟩ := turn k v kv ke
  obtain ⟨b,l,eb⟩ := s silent x u xu xe fu
  have row := pmx_project r ke xe (up _ _ _ g) g.1 ea l.1 eb
  exact co_radial axis ne ⟨k,rk,row⟩

#print axioms rcl_detect
#print axioms rcl_pin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

import ReturnSingleAxis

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
/-- Test the transverse turn with the very same probes at every
cell. This follows from the old, per-target overlap tests. -/
theorem sgl_rotate (h : cpx_base Q e o M) (step : pmx_step Q e o M)
    (q : sx_quiet Q e f) (d : pmv_turn Q D f e) (r : pmv_keep Q e o D)
    (turn : ∀ x u, M x u → Q x e → ∃ a V, pmv_turn Q V x a ∧ Aligned Q e a ∧
      (sx_quiet Q f u → ∀ y v, M y v → Q y e → sx_quiet Q f v →
        ∃ b, pmv_turn Q V y b ∧ Aligned Q e b)) :
    Bridge Q Q D ∧ ∀ x y u v, D x u → D y v → ent_same Q x y u v := by
  have sym := h.1
  have nf := pmv_live d (pmx_live sym step)
  have out := ge_off sym nf q
  have up : ∀ V a b, pmv_turn Q V a b → Bridge Q Q V :=
    fun _ _ _ => pmv_bridge sym (pmv_axis r) out
  have bridge := up _ _ _ d
  obtain ⟨zero,_,axis,_⟩ := ent_facts h
  obtain ⟨_,rot,_⟩ := rdr_geometry (cpx_read h)
  have st : co_stage Q e o := ⟨sym,zero,⟨M,h.2.1⟩,rot.1,axis⟩
  have keep : rg_keep Q e o D := by
    intro a ra
    rcases r a ra with eq|⟨U,V,p,z⟩
    · exact .inl eq
    exact .inr ⟨U,V,(cpx_pairs h).1 _ _ p,z⟩
  have seen (x : X) (ex : sx_quiet Q e x) (fx : sx_quiet Q f x) : Origin Q x := by
    obtain ⟨a,ax⟩ := step.1.2.1 x
    obtain ⟨b,bo⟩ := step.1.2.1 o
    have link := (pmx_contact sym step q).2
    have ae := (link _ _ ax).mpr ex
    have be := (link _ _ bo).mpr (fun t _ => zero t)
    obtain ⟨i,V,p,ei,c⟩ := turn a x ax ae
    obtain ⟨j,l,ej⟩ := c fx b o bo be (fun t _ => zero t)
    have row := pmx_project r ae be (up _ _ _ p) p.1 ei l.1 ej
    exact fun t xt => zero t ((pmx_row sym step.1 ax bo row t).mp xt)
  obtain ⟨_,pin⟩ := rg_pin st q nf seen
  have trial := rg_trials st q bridge d.1 pin (rg_keep_axis keep).2
  refine ⟨bridge,?_⟩
  intro x y u v xu yv H J p
  have m := (cpx_pairs h).1 H J p
  obtain ⟨i,xi⟩ := m.1.1 x
  obtain ⟨j,ij⟩ := bridge.left i
  obtain ⟨k,uk⟩ := m.1.1 u
  have row := mt_every st bridge trial m xu xi ij uk
  exact (ent_row m xi).trans ((bridge.edge ij yv).trans ((row v).trans (ent_row m uk).symm))

#print axioms sgl_rotate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

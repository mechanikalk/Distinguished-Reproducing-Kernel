import RepeatInput

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace Repeat
open Common
open EdgeTest
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {F : X → X → X}


/- The axial partner of the unit is its additive opposite. If both
   meet one script, their difference lies in every positive ball.
   Multiplication by the finite half-unit then puts the unit itself
   in every positive ball. -/
theorem edge_apart (r : ReturnsAt K e f o) (s : Driven.Script (Links K) e U)
    (a : Intersects (Links K) e U e) (b : Intersects (Links K) e U x)
    (edge : Links K e x) : False := by
  have d := r.source.diagonal.tests
  have p := r.spine
  have q := flag_spine p
  have anc := (flag_tests d).1.geometry.anchor
  have m := twin_mobile (flag_tests d) (flag_twin d)
  obtain ⟨⟨j,gj,pr⟩,fast,get⟩ := Driven.script_lift d s
  have turn := (generator_iff m).mp gj
  have base : Basis.Basic (FlagPlane (Links K) e f) (east p) (north p) j :=
    ⟨turn.panel,turn.panel.no_return (Polar.clean q anc),turn.turn⟩
  have samples := Readings.printed_samples base pr
  obtain ⟨v,rfl⟩ := (flag_lift p).onto x
  have endV := Common.script_end m samples fast ((get v).mpr b)
  have endE := Common.script_end m samples fast ((get (east p)).mpr a)
  have rv := finite_axis (param_finite (on_turn m turn) turn (.inl ⟨pr,fast,endV⟩) samples)
  obtain ⟨_,hz,add⟩ := (anchor_edge q.incidence q.moves anc rv).mp edge
  obtain ⟨hb,ops,ref,pr⟩ := m.panel.toPanel
  obtain ⟨_,dbl⟩ := ops.sum_exists hz (a:=east p) (b:=east p) (.inl rfl) (.inl rfl)
  have diff := ops.regroup ref pr hb (ops.commute hz add) dbl
    (ops.commute hz (ops.plus_zero (.inl rfl) hz))
  obtain ⟨_,ph,half⟩ := pos_half m (pos_unit m)
  obtain ⟨_,pn,bh⟩ := ratio_finite m ph
  apply unit_not_small q anc m
  intro t ht
  obtain ⟨_,pd,scale⟩ := pos_div m pn ht
  obtain ⟨_,pa,chain⟩ := close_chain m rv pd
  obtain ⟨_,mj,u,w⟩ := take_sample m (both_tails m (at_end endV pa) (at_end endE pa))
  obtain ⟨_,val⟩ := samples _ mj
  have bd := ball_to m pd diff (chain (u _ val) (w _ val))
  exact bound_mul m bh bd (half_product q half dbl) scale

/- The unit report constrains each image to the unit or its sole
   neighbour on the axis. No pairing of point streams is needed. -/
theorem pin_unit (r : ReturnsAt K e f o) (h : Repeat.Reports K e o) :
    ∃ U a, Driven.Script (Links K) e U ∧ Left K e U o e a ∧ ∀ b, Left K e U o e b → b=a := by
  obtain ⟨U,tr,⟨a,_,ha,_⟩,test⟩ := Repeat.at_axis h (pair_self K e).aligned
  have axis {x : X} (hx : Left K e U o e x) : Radial (Links K) e x :=
    (r.spine.aligned_axis _).mp (Repeat.at_orbit tr hx).aligned
  have cases_eq {x : X} (hx : Left K e U o e x) : x=e ∨ Links K e x := by
    obtain ⟨b,rb,m⟩ := Marks.total r.source.diagonal.tests (axis hx)
    have edge := m.resolve_right (fun q => (survives_unit r hx).1 q.1)
    have pb := (Repeat.shown_axis (Repeat.at_axis h ((r.spine.aligned_axis b).mpr rb))).resolve_left
      (fun eq => r.spine.origin x (links_swap (eq ▸ edge)))
    rcases test x b hx pb edge with eq|eq|eq
    · exact .inl eq
    · exact .inr (eq ▸ links_swap edge)
    exact (r.spine.unit (eq.symm ▸ r.spine.origin)).elim
  refine ⟨U,a,tr,ha,?_⟩
  intro b hb
  have ra := axis ha
  have rb := axis hb
  have ia := (unit_at r ra (survives_unit r ha).1).mp ha
  have ib := (unit_at r rb (survives_unit r hb).1).mp hb
  rcases cases_eq ha with za|za <;> rcases cases_eq hb with zb|zb
  · exact zb.trans za.symm
  · exact False.elim (Repeat.edge_apart r tr (za ▸ ia) ib zb)
  · exact False.elim (Repeat.edge_apart r tr (zb ▸ ib) ia za)
  exact Marks.unique r.source.diagonal.tests (.inl rfl) rb ra (.inl zb) (.inl za)

#print axioms edge_apart
#print axioms pin_unit

end Repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

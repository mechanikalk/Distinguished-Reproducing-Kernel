import BoundMark
/-! Extracting a bound rather than ruling out failure would supply
    unbounded Boolean search. The argument works on the returned
    relation directly, without a global choice of output function. -/

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial)
open PencilMoves (zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
open ContactsTest Fibres MotionTest ExtensionTest RealAxis

variable {X : Type} {Q U : X → X → Prop} {K : X → X → X → Prop}
variable {e f o i x : X}

theorem mark_bound_iff_ratio (d : DualTests Q e f o) :
    (∃ n, Mark Q e n ∧ NormBelow Q e f x n) ↔
    ∃ t, Flow.Positive Q e t ∧ NormBelow Q e f x t := by
  refine ⟨?_,fun ⟨_,pt,xt⟩ => numerator_bound d pt xt⟩
  rintro ⟨n,mn,xn⟩
  have p := d.1.geometry.spine
  have anc := d.1.geometry.anchor
  have pos {y : X} (my : Mark Q e y) (ne : ¬ Origin Q y) : Flow.Positive Q e y :=
    ⟨e,y,⟨depth_unit p,p.unit⟩,⟨my,ne⟩,
      (p.incidence.projective_times p.moves _ _ _).mpr (p.unit_left my.radial)⟩
  rcases p.split mn.radial with z|nz
  · have ops := Seed.moves p.incidence p.moves
    have step : NormBelow Q e f n e := ⟨e,Growth.nonnegative p anc (depth_unit p),
      ops.commute p.origin (ops.plus_zero (.inl rfl) z)⟩
    exact ⟨_,pos (depth_unit p) p.unit,norm_trans p anc xn step⟩
  exact ⟨_,pos mn nz,xn⟩

/-- A nonzero limit of the stopped reciprocal stream can be separated
    from zero by a positive radius if every reciprocal has a bound.
    Comparing the two finite tails then reveals a true bit. -/
theorem frozen_witness (h : Basis.Basic Q e f i) (p : Spine Q e f o)
    (anc : Anchor Q e) (m : Mobile Q e f i)
    (bounded : ∀ a, Radial Q e a → Continuity.Finite Q e f a)
    (bits : Nat → Bool)
    (idx : Flow.Indexed Q e f i (fun n => ⟨1,0,refined (stopAt bits n)⟩) U)
    (samples : Readings.Samples Q e U) (lim : Flow.End Q e U x)
    (rx : Radial Q e x) (nz : ¬ Origin Q x) : ∃ n, bits n=true := by
  obtain ⟨t,pt,gap⟩ := OrbitTest.inverse_gap p anc m bounded rx (zero_axis p.origin)
    (fun eq => nz (eq.symm ▸ p.origin))
  obtain ⟨j,mj,tail⟩ := lim t pt
  obtain ⟨n,nj⟩ := (Basis.mark_iff_numeral h _).mp mj
  obtain ⟨k,_,mk,rad,inside⟩ := radius_cofinal m pt
  obtain ⟨l,nk⟩ := (Basis.mark_iff_numeral h _).mp mk
  rcases stop_cases bits (n+l) with same|yes
  · obtain ⟨q,nq⟩ := h.number (n+l)
    have mq := (Basis.mark_iff_numeral h _).mpr ⟨_,nq⟩
    obtain ⟨u,hu⟩ := samples q mq
    have enc : PointEncoded Q e f i ⟨1,0,refined (stopAt bits (n+l))⟩ u := (idx nq u).mp hu
    rw [same] at enc
    have near := Repeat.code_ball h p m nk rad
      (Nat.le_trans (Nat.le_add_left l n) (refined_le (n+l))) enc
    exact False.elim (gap u (tail q mq ((Basis.later_iff h nj nq).mpr
      (Nat.le_add_right n l)) u hu) (inside near))
  exact ⟨_,yes⟩

/-- Strengthening bound_mark to a witnessed bound for all square
    values entails the limited principle of omniscience (LPO). -/
theorem search_of_bound (law : Repeat.Law K e f o)
    (bound : ∀ x, SquareValue (Links K) e f x →
      ∃ n, Mark (Links K) e n ∧ NormBelow (Links K) e f x n)
    (bits : Nat → Bool) : (∀ n, bits n=false) ∨ ∃ n, bits n=true := by
  obtain ⟨r,h,_⟩ := (Repeat.criterion K).mp law
  have d := r.source.diagonal.tests
  have g := d.1.geometry.spine
  have finite := (OrbitTest.flag_bound_iff d).mp
    (fun x sx => (mark_bound_iff_ratio d).mp (bound x sx))
  have df := flag_tests d
  have m := twin_mobile df (flag_twin d)
  obtain ⟨_,s⟩ := Repeat.has_script h
  obtain ⟨⟨j,gj,_⟩,_,_⟩ := Driven.script_lift d s
  have turn := (generator_iff m).mp gj
  have geom := df.1.geometry
  have b : Basis.Basic (FlagPlane (Links K) e f) (east g) (north g) j :=
    ⟨turn.panel,turn.panel.no_return (Polar.clean geom.spine geom.anchor),turn.turn⟩
  have mobile := on_turn m turn
  obtain ⟨V,pr,ind⟩ := Basis.trace_of_stream b (fun n => ⟨1,0,refined (stopAt bits n)⟩)
  have fast := Repeat.frozen_fast b geom.spine geom.anchor mobile bits ind
  obtain ⟨_,sc,eq⟩ := Driven.script_down d gj pr fast
  obtain ⟨z,hz,_⟩ := Repeat.hits law sc
  obtain ⟨u,rfl⟩ := (flag_lift g).onto z
  have sep := (unit_alone_iff d).mp ((germ_iff r).mp (Repeat.regular r h))
  have hit := (eq u).mpr hz
  have hu := Common.flag_hit df m sep gj pr fast hit
  have samples := Readings.printed_samples b pr
  rcases geom.spine.split hu.1 with zero|live
  · exact .inl ((Repeat.frozen_zero b geom.spine mobile bits ind samples fast hu.2).mp zero)
  exact .inr (frozen_witness b geom.spine geom.anchor mobile finite bits ind samples
    (Common.script_end m samples fast hit) hu.1 live)

#print axioms mark_bound_iff_ratio
#print axioms frozen_witness
#print axioms search_of_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release

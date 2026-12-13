import NativeRoleTwinPair

/-! The three pairwise probe hits force simultaneous confirmation on every reached clock. The plain fixed point requires no stipulated functional output. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop}

variable {B : X → Prop}

theorem Retained.reversal_tests (g : Retained K e f o B)
    (r : UnitReversal (KernelEdges K) e) : DualTests (KernelEdges K) e f o :=
  ⟨plane_tests (spine_geometry g.spine g.anchor),
    (dilation_abelian g.spine g.anchor).mpr ((unit_reversal_iff g.spine).mp r)⟩

theorem Retained.reversal_return (g : Retained K e f o B)
    (r : PairReversal (KernelEdges K) e)
    (tick : ShiftEntry (KernelEdges K) e f o e e h)
    (track : PanelTrack (KernelEdges K) e f o b h z t) :
    let Q := KernelEdges K
    CommonReturn Q (ProbeSymmetry Q) e f o t ↔ Exhaustion Q e f o t :=
  common_at_clock g.spine g.anchor (pair_reversal_order g.spine r) tick track

theorem reversal_regenerate_iff :
    IncidenceSite (KernelEdges K) e f o ∧ Populated K ∧
      Agree K (Regenerate K e f o) ∧ UnitReversal (KernelEdges K) e ↔ Datum K e f o := by
  constructor
  · rintro ⟨site,live,eq,r⟩
    have g := retained_at site live eq
    have renew : Agree K (Reapply K e f o) :=
      fun u v w => (eq u v w).trans (regenerate_renew g.spine g.anchor u v w)
    exact reapply_iff.mpr
      ⟨survey_change (renew_output (g.reversal_tests r)).1
        (fun u v w => (renew u v w).symm),renew⟩
  intro d
  obtain ⟨s,reapply⟩ := reapply_iff.mp d
  exact ⟨datum_incidence d,⟨o,e,e,s.near.unit_row e⟩,
    fun x y z => (reapply x y z).trans (regenerate_renew d.spine d.anchor x y z).symm,
    (unit_reversal_iff d.spine).mpr s.near.abelian⟩

theorem pair_regenerate_iff :
    IncidenceSite (KernelEdges K) e f o ∧ Populated K ∧
      Agree K (Regenerate K e f o) ∧ PairReversal (KernelEdges K) e ↔ Datum K e f o := by
  apply Iff.trans _ reversal_regenerate_iff
  constructor
  · rintro ⟨site,live,eq,k⟩
    have g := retained_at site live eq
    exact ⟨site,live,eq,(pair_reversal_iff g.spine g.anchor).mp k⟩
  rintro ⟨site,live,eq,k⟩
  have g := retained_at site live eq
  exact ⟨site,live,eq,(pair_reversal_iff g.spine g.anchor).mpr k⟩

theorem pair_confirmation (site : IncidenceSite (KernelEdges K) e f o)
    (live : Populated K) (eq : Agree K (Regenerate K e f o))
    (r : PairReversal (KernelEdges K) e)
    (tick : ShiftEntry (KernelEdges K) e f o e e h)
    (track : PanelTrack (KernelEdges K) e f o b h z t) :
    Confirm (KernelEdges K) K e f o t ↔ Exhaustion (KernelEdges K) e f o t := by
  have g := retained_at site live eq
  have v : PreservesProbes (KernelEdges K) K :=
    fun x y u w same a => (eq x y a).trans
      ((evolve_probes _ e f o (Exhaustion _ e f o) x y u w same a).trans (eq u w a).symm)
  exact (confirm_iff g.spine g.anchor (fun _ _ => Iff.rfl) v).trans
    (g.reversal_return r tick track)

#print axioms Retained.reversal_tests
#print axioms Retained.reversal_return
#print axioms reversal_regenerate_iff
#print axioms pair_regenerate_iff
#print axioms pair_confirmation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

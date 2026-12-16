import ReflectMatch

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
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- A change of the second marker does not require extending a choice
   of partners to all points. A live source can emit its actual sequence
   on natural indices. Every point in that sequence lies on the unit ray,
   where both frames read the same adjoint. -/
theorem pair_source {g : X} (d : DualTests Q e f o) (dg : DualTests Q e g o)
    (twin : TwinRepresentative Q e g) (b : Basis.Basic Q e g i)
    (src : Continuity.Source Q e U) : PairedRun Q e f U := by
  have h := d.1.geometry
  have hg := dg.1.geometry
  have m₀ := twin_mobile dg twin
  obtain ⟨j,gj,pr⟩ := src.1
  obtain ⟨V,disp⟩ := (Basis.live_iff b).mp src.2.2
  obtain ⟨r,_,_,_,pair⟩ := twin
  have partner (n : Nat) : Twin Q e f (V n) (r (V n)) := by
    obtain ⟨k,key⟩ := b.number n
    have mk := (Basis.mark_iff_numeral b k).mpr ⟨n,key⟩
    have rv := map_sample_axis m₀ src.2.1 mk ((disp key _).mpr rfl)
    have old := (pair (V n)).axis hg.spine rv
    have star := (projective_star_iff hg.spine).mpr (adjoint_conjugate hg.spine hg.anchor old)
    exact adjoint_motion h.spine ((conjugate_iff h.spine h.anchor).mp
      ((projective_star_iff h.spine).mp star))
  refine ⟨j,gj,pr,src.2.1,Nat,0,Nat.succ,fun n => ⟨V n,r (V n),partner n⟩,?_⟩
  intro k mk x
  obtain ⟨n,key⟩ := (Basis.mark_iff_numeral b k).mp mk
  have state := Basis.trace_iff b (next:=Nat.succ) (z:=0) (fun n => n) rfl (fun _ => rfl) key
  apply (disp key x).trans
  exact ⟨fun v => ⟨n,(state n).mpr rfl,v⟩,
    fun ⟨y,t,v⟩ => (congrArg V ((state y).mp t).symm).trans v⟩

theorem matching_of_realization (r : ReturnsAt K e f o) {a b : X}
    (v : RealizesKernel Q a b i K) : Matching (Links K) e f := by
  obtain ⟨k,r',sup⟩ := realization_marks (datum_full r.datum) v
  obtain ⟨ko,ae⟩ := r.source.chart_marks r'.source
  subst k a
  have d := r.source.diagonal.tests
  have dg := r'.source.diagonal.tests
  have twin := (total_support_iff_no_huge.mp sup).2.1
  have tri := transfer_three v.1 (realizes_links v)
  obtain ⟨exist,cov,unit⟩ := (twin_meets_iff dg twin).mpr ⟨i,tri⟩
  apply (Marks.matching_iff d).mpr
  refine ⟨?_,?_,unit⟩
  · rintro U ⟨j,gj,pr,speed,live⟩
    exact exist U ((paired_source_iff twin).mpr ⟨⟨j,gj,pr⟩,speed,paired_live live⟩)
  have change {x : X} (hit : ∃ U, PairedRun (Links K) e b U ∧ Intersects (Links K) e U x) :
      ∃ U, PairedRun (Links K) e f U ∧ Intersects (Links K) e U x := by
    obtain ⟨U,run,h⟩ := hit
    exact ⟨U,pair_source d dg twin (Basis.basic_of_three tri) ((paired_source_iff twin).mp run),h⟩
  exact fun x y rx ry edge => (cov x y rx ry edge).imp change change

theorem closed_matching (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (c : Flow.ClosedTable (Entries F)) : Matching (Links (Entries F)) e f := by
  obtain ⟨_,_,_,_,v,_⟩ := closed_whole_realized.mp ⟨c,datum_full r.datum⟩
  exact matching_of_realization r v

theorem lift_closed (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    Flow.ClosedTable (Entries (flag_function F r)) ↔ Matching (Links (Entries F)) e f := by
  constructor
  · intro c
    exact (lift_matching F r).mp (closed_matching _ (lift_return F r) c)
  intro match'
  obtain ⟨s,v,_⟩ := orbit_selection.mp r
  obtain ⟨_,_,_,eq,_,_,_,j,b,g⟩ := (select_marks F s v match').2
  have graph := flag_entries F r
  exact (closed_whole_realized.mpr ⟨_,_,_,j,⟨g.1,fun x y z =>
    (graph x y z).symm.trans ((eq x y z).trans (g.2 x y z))⟩,b.limits⟩).1

#print axioms pair_source
#print axioms matching_of_realization
#print axioms closed_matching
#print axioms lift_closed
end ReflectionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

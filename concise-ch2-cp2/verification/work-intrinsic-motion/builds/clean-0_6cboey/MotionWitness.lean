import MotionUnit

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
open Probes (Entries)
open ReflectionTest
open NativeIncidenceDiagram (StableEquality)
open MotionTest
namespace MotionModels

/- One and the same constructed table contains a regular trace which
   generates all motions with offset and another trace for which every
   prefix is attainable but no nonzero input survives at any offset. -/
theorem obstruction :
    let K := Entries (compactPoint (F:=Extension))
    let P := Links K
    WholeComparison K ∧ ReturnsAt K pe pf po ∧ CentreRoots K ∧
    Readings.Periodic P pe pf ∧ GermInvariant K pe po ∧
    (∃ V, MotionTest.Trace P pe V ∧ Regular K pe V ∧ ¬Rebase K pe po V ∧
      ∀ M N, LinkedPair K M N →
        ∃ c, Radial P pe c ∧ Returns K pe V c ∧ Included K pe c V M N ∧
          ∀ b, Included K pe b V M N → b=c) ∧
    (∃ U, MotionTest.Trace P pe U ∧
      (∀ k, Mark P pe k → ∃ c M N, (c=po ∨ c=pe) ∧ Pass K pe U c k M N) ∧
      (∀ c, ¬ Returns K pe U c) ∧
      ∀ c x y, ¬Origin P x → ¬Left K pe U c x y ∧ ¬Right K pe U c x y) ∧
    ¬Invariant K pe ∧ ¬RangeLaw K pe po ∧ ¬Reproduces K pe po := by
  intro K P
  obtain ⟨_,whole,roots,r,periodic,unit,⟨U,w,none,_⟩,⟨x,y,rx,ry,edge,lost⟩,_⟩ :=
    Escape.exact_boundary
  have d := r.source.diagonal.tests
  have germ := (germ_iff r).mpr unit
  have miss : ¬Invariant K pe := by
    intro inv
    have visible := (range_iff r).mp ((centre_range r).mpr ⟨roots,inv⟩)
    obtain ⟨V,tr,hit⟩ := (seen_zero_shift d rx ry edge).mp
      ((seen_iff d).mpr ((orbit_iff r).mp visible) x rx (fun h => h y edge))
    obtain ⟨a,b⟩ := lost V ((axis_run d).mp ((trace_iff d).mp tr))
    exact hit.elim a b
  have bad : ¬RangeLaw K pe po := fun law => miss ((centre_range r).mp law).2
  obtain ⟨V,tr,reg⟩ := (one_regular r).mpr ⟨roots,germ⟩
  have run := (axis_run d).mpr w
  refine ⟨whole,r,roots,periodic,germ,⟨V,tr,reg,fun h => bad ((rebase_iff r tr reg).mp h),
    fun _ _ g => atlas r ((trace_iff d).mp tr) reg g⟩,
    ⟨U,(trace_iff d).mpr run,fun _ => prefix_pass r run,?_,?_⟩,
    miss,bad,fun h => bad (full_range r h).1⟩
  · intro c ret
    obtain ⟨a,l⟩ := ret.1.1 pe
    obtain ⟨z,_,hit⟩ := (survives_unit r l).2
    exact none z hit
  intro c a b nz
  constructor
  · intro l
    obtain ⟨z,_,_,_,_,_,_,_,hit⟩ := persist_left r l nz
    exact none z hit
  intro t
  obtain ⟨z,_,_,_,_,_,_,_,hit⟩ := persist_right r t nz
  exact none z hit

theorem recorded_obstruction : VerifiedBit constructedTable (
    let K := Entries (compactPoint (F:=Extension))
    let P := Links K
    WholeComparison K ∧ ReturnsAt K pe pf po ∧ CentreRoots K ∧
    Readings.Periodic P pe pf ∧ GermInvariant K pe po ∧
    (∃ V, MotionTest.Trace P pe V ∧ Regular K pe V ∧ ¬Rebase K pe po V ∧
      ∀ M N, LinkedPair K M N →
        ∃ c, Radial P pe c ∧ Returns K pe V c ∧ Included K pe c V M N ∧
          ∀ b, Included K pe b V M N → b=c) ∧
    (∃ U, MotionTest.Trace P pe U ∧
      (∀ k, Mark P pe k → ∃ c M N, (c=po ∨ c=pe) ∧ Pass K pe U c k M N) ∧
      (∀ c, ¬ Returns K pe U c) ∧
      ∀ c x y, ¬Origin P x → ¬Left K pe U c x y ∧ ¬Right K pe U c x y) ∧
    ¬Invariant K pe ∧ ¬RangeLaw K pe po ∧ ¬Reproduces K pe po) :=
  verify_proof _ obstruction

#print axioms obstruction
#print axioms recorded_obstruction
end MotionModels
end Concise.FieldModel

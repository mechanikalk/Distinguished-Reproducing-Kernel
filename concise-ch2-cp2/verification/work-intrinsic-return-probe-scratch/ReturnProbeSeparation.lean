import ReturnProbeEligible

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

/-- For each row there is an orbit-selected reference whose axis
contains a representative of that row. -/
theorem pc_reach (h : cf_datum Q) (y : X) :
    ∃ x, (∃ G a, sc_pair Q G G ∧ G x a ∧ Q x a) ∧ Aligned Q x y := by
  obtain ⟨e,o,M,fm⟩ := h.2
  have g := (cf_unmarked fm).2.2.2
  obtain ⟨_,_,_,f,D,q,d,fe,_,obs⟩ := fm
  have hit := (pc_probe g q d fe).mpr obs
  obtain ⟨w,T,t,yw,ew⟩ := g.2.2.2.1 y
  obtain ⟨x,xe⟩ := t.right e
  exact ⟨x,(pc_orbit h hit x).mpr ⟨_,t.flip,xe⟩,(ir_aligned t xe yw).mpr ew⟩

/-- The point test alone suffices everywhere if and only if labels
with the same comparison row are equal. -/
theorem pc_all (h : cf_datum Q) :
    (∀ x, (∃ G a, sc_pair Q G G ∧ G x a ∧ Q x a) → ∃ K L, rf_solution Q x K L) ↔
    (∀ x y, SameRow Q x y → x=y) := by
  constructor
  · intro all x y same
    obtain ⟨t,hit,w,rad,row⟩ := pc_reach h y
    obtain ⟨_,_,s⟩ := all t hit
    exact (s.1 rad (fun i => (same i).trans (row i).symm)).trans
      (s.1 rad (fun i => (row i).symm)).symm
  intro sep x hit
  exact (pc_eligible h x).mpr ⟨fun _ s => sep _ _ s,hit⟩

/-- Distinct names for one row supply a concrete point passing the
orbit observation that cannot literally be a reference. -/
theorem pc_gap (h : cf_datum Q) (same : SameRow Q x y) (ne : x≠y) :
    ∃ t, (∃ G a, sc_pair Q G G ∧ G t a ∧ Q t a) ∧
      ¬ DistinctAxis Q t ∧ ¬ ∃ K L, rf_solution Q t K L := by
  obtain ⟨t,hit,w,rad,row⟩ := pc_reach h y
  have bad : ¬ DistinctAxis Q t := fun p => ne ((p rad
    (fun i => (same i).trans (row i).symm)).trans (p rad (fun i => (row i).symm)).symm)
  exact ⟨t,hit,bad,fun s => bad (((pc_eligible h t).mp s).1)⟩

/-- From every instance build another instance with a duplicate
name and a positive orbit comparison failing literal eligibility.
The construction uses the recovered chart, without a field model. -/
theorem pc_duplicate (h : cf_datum Q) :
    ∃ (Y : Type) (R : Y → Y → Prop) (t : Y), cf_datum R ∧
      (∃ G a, sc_pair R G G ∧ G t a ∧ R t a) ∧
      ¬ DistinctAxis R t ∧ ¬ ∃ K L, rf_solution R t K L := by
  obtain ⟨test,e,o,M,fm⟩ := h
  obtain ⟨_,_,_,process,_⟩ := cf_normalize fm test
  have g := mt_equivalent.mp (uc_equivalent.mp process)
  obtain ⟨Y,R,F,E,I,O,d,sep,_,de,dz,p,anc⟩ := co_plane g
  obtain ⟨st,rep⟩ := co_start g d de dz sep p anc
  obtain ⟨sym,ho,_,_,turn,dec,_,_,_⟩ := sc_copy_all st rep
  let S := sc_thin_pull I R
  have base : ir_base S (some E) (some O) :=
    ⟨sym,ho,sc_copy_shift (sc_shift_of st),turn,dec⟩
  obtain ⟨_,j⟩ := ex_marked.mpr ⟨base,sc_copy_cycle st rep⟩
  have u := uc_equivalent.mpr (mt_equivalent.mpr (co_motion.mpr (gr_exact.mpr j)))
  have v : cf_datum S := ⟨u.2,_,_,_,cf_plain u.1⟩
  have same : SameRow S none (some I) := fun _ => Iff.rfl
  obtain ⟨t,r⟩ := pc_gap v same (fun eq => nomatch eq)
  exact ⟨_,S,t,v,r⟩

#print axioms pc_reach
#print axioms pc_all
#print axioms pc_gap
#print axioms pc_duplicate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

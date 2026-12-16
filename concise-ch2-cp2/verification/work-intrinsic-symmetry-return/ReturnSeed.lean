import ReturnTrace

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

namespace SymReturn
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

/- The two hands may come from different paired motions. Each still
   fixes the origin. No copying law is needed to read this cell. -/
theorem origin_value (r : ReturnsAt (Entries F) e f o)
    (s : Redo (Entries F) e U o o z) : z=e := by
  obtain ⟨c,a,b,l,h,v⟩ := s
  obtain ⟨_,_,p,ma⟩ := l o (.zero r.spine.origin)
  obtain ⟨_,_,q,nb⟩ := h o (.zero r.spine.origin)
  have ao := r.spine.pin ((p.1.zero ma).mp r.spine.origin)
  have bo := r.spine.pin ((q.1.swap.zero nb).mp r.spine.origin)
  subst a b
  exact (show F o o=z from v).symm.trans (r.1.1 o)

theorem reuse_hit (r : ReturnsAt (Entries F) e f o)
    (s : Redo (Entries F) e U x y z)
    (again : Redo (Entries F) e U z a b ∨ Redo (Entries F) e U a z b) :
    ∃ u, Intersects (Links (Entries F)) e U u := by
  rcases nonzero_input r.spine x with ox|nx
  · rcases nonzero_input r.spine y with oy|ny
    · have ze := origin_value r (U:=U) (z:=z) (by rw [r.spine.pin ox,r.spine.pin oy] at s; exact s)
      have nz : ¬ Origin (Links (Entries F)) z := fun q => r.spine.unit (ze ▸ q)
      exact again.elim (fun v => redo_hit r v (.inl nz)) (fun v => redo_hit r v (.inr nz))
    exact redo_hit r s (.inr ny)
  exact redo_hit r s (.inl nx)

/- One trace is required to have at most one value at one cell.
   A single continuation of this trace supplies the missing existence.
   Invariance now propagates the result to copying across the axis. -/
theorem derive_copy (r : ReturnsAt (Entries F) e f o)
    (sym : MotionTest.Invariant (Entries F) e)
    (tr : MotionTest.Trace (Links (Entries F)) e U)
    (edge : Links (Entries F) e v)
    (unique : ∀ a b, Redo (Entries F) e U e v a → Redo (Entries F) e U e v b → a=b)
    (hit : ∃ z, Intersects (Links (Entries F)) e U z) :
    ∃ t, Copies F e o t := by
  have run := (trace_iff r.source.diagonal.tests).mp tr
  have ev := (zero_cell F r _ _).mpr edge
  have cell := (redo_active r run).mpr hit e v o ev
  have eq := (redo_cell_iff F r run ev).mp (by
    intro z
    exact ⟨fun h => (ev.symm.trans h) ▸ cell,fun s => ev.trans (unique o z cell s)⟩)
  obtain ⟨roots,germ⟩ := (one_regular r).mp ⟨_,tr,eq⟩
  have rows := (rows_iff_invariant F r).mpr ⟨roots,germ,sym⟩
  obtain ⟨w,tg⟩ := redo_partner F r
  exact ⟨w,(copy_iff F r).mpr ⟨rows,tg⟩⟩

theorem seed_iff (r : ReturnsAt (Entries F) e f o) :
    let K := Entries F
    (∃ t, Copies F e o t) ↔
      MotionTest.Invariant K e ∧ ∃ U v, MotionTest.Trace (Links K) e U ∧ Links K e v ∧
        (∀ a b, Redo K e U e v a → Redo K e U e v b → a=b) ∧
        ∃ j V, MotionTest.Trace (Links (Redo K e U)) j V := by
  intro K
  constructor
  · rintro ⟨t,cp⟩
    have rows := pair_rows_all r cp
    obtain ⟨roots,_,inv⟩ := (rows_iff_invariant F r).mp rows
    obtain ⟨U,tr,hit⟩ := unit_trace r roots
    have u := (readout_iff F r).mpr tr
    have eq := back_on_hit r cp u ⟨_,hit⟩
    obtain ⟨w,_,z⟩ := redo_partner F r
    refine ⟨inv,U,w,tr,(zero_cell F r _ _).mp z,?_,(next_iff F r cp u).mpr eq⟩
    exact fun a b s t => (show F e w=a from (eq e w a).mpr s).symm.trans ((eq e w b).mpr t)
  rintro ⟨inv,_,_,tr,edge,h,_,_,next⟩
  exact derive_copy r inv tr edge h (next_hit r next)

#print axioms origin_value
#print axioms reuse_hit
#print axioms derive_copy
#print axioms seed_iff

end SymReturn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

import ReturnPolarityKeep
import ReturnPolarityLift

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


variable {L : X → X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {E O : Y} {N' : Y → Y → Prop}

/-- Evaluate one retained seed on the rows. Either of its incidence
    tables may be the input. The supplied name of the unit must be
    unambiguous along its own axis. -/
def po_observe (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  DistinctAxis Q e ∧
  ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E O : Y) (T : Y → Y → Y → Prop),
    (Bridge Q R G ∨ Bridge Q (po_other R) G) ∧ G e E ∧ po_keep R E O T ∧
    ir_carry G K T ∧ ir_carry G L (sh_table T)

/-- Read either side of the same correspondence without changing
    its point matching. -/
theorem po_focus (g : gr_return R E O N') (b : Bridge Q R G ∨ Bridge Q (po_other R) G) :
    Bridge (po_core Q) R G := by
  have v := po_clean (uf_return.mpr ⟨_,_,_,g⟩)
  rcases b with b|b
  · exact ⟨b.left,b.right,fun h k => ((po_core_map b).edge h k).trans (v _ _)⟩
  have s := po_unordered ⟨_,_,_,g.1⟩
  exact ⟨b.left,b.right,fun h k => ((po_core_map b).edge h k).trans
    ((s _ _).trans (v _ _))⟩

theorem po_start (h : gr_return R E O N') (b : Bridge Q R G ∨ Bridge Q (po_other R) G)
    (de : G e E) (p : DistinctAxis Q e) : po_datum Q := by
  rcases b with b|b
  · obtain ⟨o,dz⟩ := b.right O
    exact ⟨_,_,_,(gr_exact.mpr (ex_transport (gr_exact.mp h) b.flip de dz p)).1⟩
  exact po_lift h b de p

theorem po_out (q : po_datum Q) (b : Bridge (po_core Q) R G) :
    Bridge Q R G ∨ Bridge Q (po_other R) G := by
  rcases po_sides q with ⟨v,_⟩|⟨_,v⟩
  · exact .inl ⟨b.left,b.right,fun h k => (v _ _).symm.trans (b.edge h k)⟩
  exact .inr ⟨b.left,b.right,fun h k => (v _ _).symm.trans ((po_other_map b).edge h k)⟩

/-- The raw observation itself supplies compact return and determines
    both comparisons on the original names. -/
theorem po_sound (t : po_observe Q e K L) :
    po_datum Q ∧ ∃ o M, gr_return (po_core Q) e o M ∧ uf_reply (po_core Q) e o K L := by
  obtain ⟨p,Y,R,G,E,O,T,b,de,k,plus,minus⟩ := t
  obtain ⟨_,⟨N,g⟩,r⟩ := po_trial_return (po_keep_iff.mp k)
  have q := po_start g b de p
  have d := po_focus g b
  obtain ⟨o,dz⟩ := d.right O
  have s : DistinctAxis (po_core Q) e := (po_pin q e).mpr p
  have h := gr_exact.mpr (ex_transport (gr_exact.mp g) d.flip de dz s)
  obtain ⟨a,c⟩ := (uf_test g).mp r
  have dual := ir_carry_dual s (uf_pin g.1) d de
  refine ⟨q,o,_,h,(uf_test h).mpr ⟨?_,?_⟩⟩
  · intro x y z
    obtain ⟨u,dx⟩ := d.left x
    obtain ⟨v,dy⟩ := d.left y
    obtain ⟨w,dw⟩ := d.left z
    exact (plus dx dy dw).trans ((a u v w).trans (dual true dx dy dw).symm)
  intro x y z
  obtain ⟨u,dx⟩ := d.left x
  obtain ⟨v,dy⟩ := d.left y
  obtain ⟨w,dw⟩ := d.left z
  exact (minus dx dy dw).trans ((c u v w).trans (dual false dx dy dw).symm)

#print axioms po_observe
#print axioms po_focus
#print axioms po_start
#print axioms po_out
#print axioms po_sound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

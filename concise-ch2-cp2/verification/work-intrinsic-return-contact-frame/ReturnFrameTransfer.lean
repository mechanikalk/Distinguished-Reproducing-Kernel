import ReturnUnitRecord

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


/-- A walk can be replayed in a second incidence with the same
empty rows and quiet directions. Match its layers pointwise so no
equality of predicates is necessary. -/
theorem cf_walk_transfer {R : X → X → Prop}
    (quiet : ∀ x y, sx_quiet R x y ↔ sx_quiet Q x y)
    (org : ∀ x, Origin R x ↔ Origin Q x) (w : ge_walk Q e M S a) :
    ∃ B, ge_walk R e M B a ∧ ∀ x, B x ↔ S x := by
  apply w (fun A x => ∃ B, ge_walk R e M B x ∧ ∀ z, B z ↔ A z)
  · intro x ex
    exact ⟨sx_quiet R e,fun _ init _ => init x ex,quiet e⟩
  rintro A x y ⟨B,r,eq⟩ xy
  refine ⟨sx_next R B,fun P init step => step B x y (r P init step) xy,?_⟩
  intro z
  exact exists_congr fun t => and_congr (not_congr (org t))
    (and_congr (eq t) (quiet t z))

/-- The unique empty row is fixed by every incidence bridge.
Thus the same bridge preserves the opposite presentation. -/
theorem cf_flip_bridge (zero : ∀ x, Origin Q x ↔ x=o) (d : Bridge Q Q D) :
    Bridge (po_flip Q o) (po_flip Q o) D := by
  obtain ⟨x,ox⟩ := d.left o
  have eq := (zero x).mp ((d.origin ox).mp ((zero o).mpr rfl))
  exact po_carry d (eq ▸ ox)

/-- Pull the isolating column back along the opposite motion. Every
possible image of the new column yields the same comparison, even
when the names of the image need not agree. -/
theorem cf_flip_trials (p : po_map Q o)
    (ray : ∀ x y, Radial (po_flip Q o) x y ↔ Radial Q x y)
    (quiet : ∀ x y, sx_quiet (po_flip Q o) x y ↔ sx_quiet Q x y)
    (org : ∀ x, Origin (po_flip Q o) x ↔ Origin Q x)
    (pair : ∀ H J, sc_pair (po_flip Q o) H J ↔ sc_pair Q H J)
    (trial : co_trials Q e o D) : co_trials (po_flip Q o) e o D := by
  intro a ra
  rcases trial _ ((ray _ _).mp ra) with eq|⟨H,J,S,k,h,w,sa,ak,pin,test⟩
  · exact .inl eq
  obtain ⟨B,v,eq⟩ := cf_walk_transfer quiet org w
  obtain ⟨l,lk⟩ := p.1.1.2.1 k
  refine .inr ⟨H,J,B,l,(pair _ _).mpr h,v,(eq a).mpr sa,⟨k,lk,ak⟩,?_,
    (uc_common p.1).mp test⟩
  rintro z bz ⟨t,lt,zt⟩
  obtain ⟨u,uz⟩ := p.1.1.2.1 z
  exact pin z ((eq z).mp bz) ((p.1.2.2 uz lk).mp ((p.1.2.2 uz lt).mpr zt))

/-- Both the general alignments and the selected transverse return
use the very same bridges after the column reversal. -/
theorem cf_flip_turns (zero : ∀ x, Origin Q x ↔ x=o) (p : po_map Q o)
    (ray : ∀ x y, Radial (po_flip Q o) x y ↔ Radial Q x y)
    (al : ∀ x y, Aligned (po_flip Q o) x y ↔ Aligned Q x y)
    (quiet : ∀ x y, sx_quiet (po_flip Q o) x y ↔ sx_quiet Q x y)
    (org : ∀ x, Origin (po_flip Q o) x ↔ Origin Q x)
    (pair : ∀ H J, sc_pair (po_flip Q o) H J ↔ sc_pair Q H J)
    (turns : co_turns Q e o) : co_turns (po_flip Q o) e o := by
  obtain ⟨turn,f,D,q,d,fe,trial⟩ := turns
  refine ⟨?_,f,D,(quiet _ _).mpr q,cf_flip_bridge zero d,fe,
    cf_flip_trials p ray quiet org pair trial⟩
  intro x
  obtain ⟨y,T,m,xy,ey⟩ := turn x
  exact ⟨y,T,cf_flip_bridge zero m,xy,(al _ _).mpr ey⟩

#print axioms cf_walk_transfer
#print axioms cf_flip_bridge
#print axioms cf_flip_trials
#print axioms cf_flip_turns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

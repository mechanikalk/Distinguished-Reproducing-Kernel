import ObservedMinus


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

local notation "L" => Links K

/-- No existing diagonal can keep its input as its output. -/
theorem ob_strict (q : ob_frame K e f o) (a : X) : ¬ K a a a := by
  intro cell
  apply ob_weak q
  rintro ⟨_,_,r⟩
  obtain ⟨y,⟨m,hm,mm⟩,_,new,_⟩ := se_fresh r (Release.single a) ⟨a,rfl⟩
  change m=a at hm
  subst m
  have eq := datum_functional r.datum _ _ _ _ mm cell
  subst y
  exact new a rfl (fun _ => Iff.rfl)

/-- The clock entry is live, and the stop and entry both differ
    from the initial unit. No preselected clock length is needed. -/
theorem ob_clock (q : ob_frame K e f o) (tick : JointEntry K e f o e e h)
    (stop : JointStop K e f o t) (path : JointTrack K e f o a h z t) :
    t≠e ∧ h≠e ∧ h≠o := by
  obtain ⟨w,M,pair,sl,oe,wh⟩ := id tick
  have addr : Address K e e := ⟨w,pair⟩
  have no (tr : JointTrack K e f o h h e t) := ob_strict q e
    ((q.1.read _ _ _).mpr ⟨addr,addr,h,t,h,tick,stop,tick,tr⟩)
  refine ⟨?_,?_,?_⟩
  · intro eq
    subst t
    exact no (fun _ init _ => init)
  · intro eq
    subst h
    exact no (joint_track_unit q.2.2.1 (sl.along oe) path)
  intro eq
  subst h
  apply ob_weak q
  rintro ⟨i,pi,r⟩
  have p := r.spine
  have u := (axis_pairing p r.1.2.2.1 e e w).mp pair
  obtain rfl := (probe_equal p u (p.unit_pair (.inl rfl))).mp (fun _ _ => Iff.rfl)
  have s := ob_slide pi sl
  exact (lg_miss r s oe wh).2 (lg_predecessor r s oe wh)

/-- Extract the first simultaneous panel directly by induction
    on the return track. The alternative is an unchanged clock. -/
theorem ob_first (path : JointTrack K e f o a h z t) (ne : t≠e) :
    ∃ b, JointPanel K e f o e h b e := by
  let P := fun (_ y : X) => y=e ∨ ∃ b, JointPanel K e f o e h b e
  exact (path P (.inl rfl) (by
    rintro x y u v (rfl|prev) _ tick
    · exact .inr ⟨v,tick⟩
    exact .inr prev)).resolve_left ne

/-- The original transverse representative can be rescaled. -/
theorem ob_height (r : ReturnsAt K e i o) (fi : Partner K f i) :
    ∃ d, Grid L e i o d f ∧ ¬ Origin L d ∧ ¬ Origin L f := by
  have p := r.spine
  have live := (pair_back fi).live p.upright
  obtain ⟨a,d,g⟩ := p.cover f
  have eq := p.silent g.1 (link ((p.vertical f).mpr (pair_back fi).aligned) (flip g.2.2.1))
  subst a
  refine ⟨_,g,?_,live⟩
  intro hd
  have z := p.pin hd
  subst d
  exact live ((p.incidence.strip _ _ _ p.origin g).symm ▸ p.origin)

theorem ob_change (q : ob_frame K e f o)
    (gy : Grid L e f o h y) (gv : Grid L e f o e v) (different : h≠e) : v≠y := by
  intro eq
  subst v
  apply ob_weak q
  rintro ⟨i,fi,r⟩
  obtain ⟨_,gf,nd,nf⟩ := ob_height r fi
  have p := r.spine
  obtain ⟨_,prod⟩ := p.product gy.2.1 gf.2.1
  have mul := p.unit_left gf.2.1
  have u := (px_grid p gf nf prod _ _).mp gy
  have z := (px_grid p gf nf mul _ _).mp gv
  obtain rfl := p.height u z (fun _ => Iff.rfl)
  exact different (p.cancel_right nd prod mul)

#print axioms ob_strict
#print axioms ob_clock
#print axioms ob_first
#print axioms ob_height
#print axioms ob_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

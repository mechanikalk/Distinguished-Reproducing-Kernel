import PairRoots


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

/-- If d is the cube of u and the square of b, then (b/u)^3 = b.
    This works for either root of a live emitted label. -/
theorem pp_emit_root (r : ReturnsAt K e f o)
    (xy : K x y d) (nd : ¬ Origin (Links K) d)
    (bb : Times (Links K) e f b b d) : ∃ a, K a e b := by
  obtain ⟨p,_,ab,ag⟩ := geometry r
  obtain ⟨u,_,v,uu,vu⟩ := (ag _ _ _).mp xy
  have du : Cube (Links K) e u d := ⟨v,uu,vu⟩
  have mul := p.incidence.projective_times p.moves
  have ru := (product_axes ((mul _ _ _).mp vu)).2
  have nu := Temperature.live_right p ((mul _ _ _).mp vu) nd
  have rb := (product_axes bb).1
  obtain ⟨q,rq,qu,_⟩ := p.divide_right ru nu rb
  obtain ⟨j,qq⟩ := p.product rq rq
  obtain ⟨l,jq⟩ := p.product (product_axis qq) rq
  have ql : Cube (Links K) e q l := ⟨j,(mul _ _ _).mpr qq,(mul _ _ _).mpr jq⟩
  obtain ⟨z,db⟩ := p.product (product_axis bb) rb
  have cb : Cube (Links K) e b z := ⟨d,(mul _ _ _).mpr bb,(mul _ _ _).mpr db⟩
  have lb := p.cancel_right nd (cube_product p ab qu ql du cb) (ab db)
  exact pp_emit r rq (lb ▸ ql)

/-- Remove repetitions using equality on the pencil only. -/
theorem pp_sites (p : Spine Q e f o) {S : X → Prop} (batch : Batch S)
    (rad : ∀ x, S x → Radial Q e x) :
    ∃ U, FiniteSites U ∧ ∀ x, S x ↔ U x := by
  obtain ⟨T,ft,read⟩ := batch
  have h := ft (fun A => (∀ x, A x → Radial Q e x) →
      ∃ U, FiniteSites U ∧ ∀ x, A x ↔ U x)
    (fun _ => ⟨_,FiniteSites.empty,fun _ => Iff.rfl⟩) (by
      intro A a ih ra
      obtain ⟨U,fu,same⟩ := ih (fun x ax => ra x (.inl ax))
      rcases fu.find (fun x => x=a) (fun x ux =>
        axis_split p (ra x (.inl ((same x).mpr ux))) (ra a (.inr rfl))) with ⟨x,hx,rfl⟩|no
      · exact ⟨U,fu,fun y => ⟨fun g => g.elim (same y).mp (fun z => z.symm ▸ hx),
          fun uy => .inl ((same y).mpr uy)⟩⟩
      exact ⟨_,fu.insert (x:=a) (fun ha => no a ha rfl),fun x => or_congr (same x) Iff.rfl⟩)
  obtain ⟨U,fu,eq⟩ := h (fun x tx => rad x ((read x).mpr tx))
  exact ⟨U,fu,fun x => (read x).trans (eq x)⟩

/-- A finite batch cannot contain both roots of every live label. -/
theorem pp_open_batch (r : ReturnsAt K e f o) (h : script_sign_history K)
    {S : X → Prop} (batch : Batch S) (inh : ∃ d, S d)
    (cells : ∀ d, S d → d≠o ∧ ∃ x y, K x y d) :
    ∃ d a s t u, S d ∧ K a e s ∧ K e a t ∧ K s t u ∧ K d e u ∧
      Times (Links K) e f s s d ∧ ¬ S s := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  have live (d : X) (sd : S d) : Radial (Links K) e d ∧ ¬ Origin (Links K) d := by
    obtain ⟨ne,_,_,xy⟩ := cells d sd
    exact ⟨lg_radial r.2 xy,fun z => ne (p.pin z)⟩
  obtain ⟨U,fu,eq⟩ := pp_sites p batch (fun d sd => (live d sd).1)
  obtain ⟨k,sk⟩ := inh
  obtain ⟨d,s,ud,sq,_,out⟩ := script_sign_fresh p ab
    ((script_sign_squares_iff r).mp ((script_sign_history_iff r).mp h)) fu
    ⟨k,(eq k).mp sk⟩ (fun a ha => live a ((eq a).mpr ha))
  have sd := (eq d).mpr ud
  obtain ⟨_,_,_,xy⟩ := cells d sd
  obtain ⟨a,ae⟩ := pp_emit_root r xy (live d sd).2 sq
  obtain ⟨t,ea⟩ := Escape.table_value r e a
  obtain ⟨u,st,de⟩ := pp_square r ae ea sq
  exact ⟨d,a,s,t,u,sd,ae,ea,st,de,sq,fun old => out ((eq s).mp old)⟩

#print axioms pp_emit_root
#print axioms pp_sites
#print axioms pp_open_batch
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

import PairOpen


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

theorem pp_between {s : X} (r : ReturnsAt K e f o) (ne : d≠e) (aa : K a a s)
    (sq : Times (Links K) e f s s d) :
    NormLess (Links K) e e s ∧ NormLess (Links K) e s d := by
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨ss,es,_⟩ := Temperature.diagonal r aa
  have se : s≠e := by
    rintro rfl
    exact ne (p.incidence.rays.single sq (p.unit_left (.inl rfl)))
  have na : ¬ Origin (Links K) a := fun ha => se ((ball_compact_unit r aa).mpr ha)
  have rs := (product_axes sq).1
  have one : Power (Links K) e f s 1 s := ⟨e,⟨rs,rfl⟩,p.unit_left rs⟩
  exact ⟨⟨(norm_test p anc _ _).mpr es,Ne.symm se⟩,
    Temperature.strict_power r aa na (show 1 < 2 from Nat.le.refl) one ⟨s,one,sq⟩⟩

/-- The diagonal case cannot use the negative root. Instead
    strict descent toward the unit precludes a finite cycle. -/
theorem pp_diag_batch (r : ReturnsAt K e f o) (h : script_sign_history K)
    {S : X → Prop} (batch : Batch S) (inh : ∃ d, S d)
    (cells : ∀ d, S d → d≠e ∧ ∃ x, K x x d) :
    ∃ d a s u, S d ∧ K a a s ∧ K s s u ∧ K d e u ∧
      NormLess (Links K) e e s ∧ NormLess (Links K) e s d ∧ ¬ S s := by
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨T,fin,eq⟩ := batch
  have data (d : X) (td : T d) := cells d ((eq d).mpr td)
  have rad (d : X) (td : T d) : Radial (Links K) e d := by
    obtain ⟨_,_,xx⟩ := data d td
    exact lg_radial r.2 xx
  have mem (s : X) (rs : Radial (Links K) e s) : T s ∨ ¬ T s := by
    rcases Release.search fin (fun d => d=s) (fun d td => axis_split p (rad d td) rs)
        with ⟨d,td,rfl⟩|no
    · exact .inl td
    exact .inr (fun ts => no s ts rfl)
  let Fresh := fun d => ∃ a s u, K a a s ∧ K s s u ∧ K d e u ∧ ¬ T s
  have split (d : X) (td : T d) :
      Fresh d ∨ (¬ Fresh d ∧ ∃ s, T s ∧ NormLess (Links K) e s d) := by
    obtain ⟨ne,x,xx⟩ := data d td
    have ladder := ((positive_joint_iff r).mp ((script_sign_history_iff r).mp h)).2
    obtain ⟨a,s,u,aa,ss,de⟩ := ladder x d xx
    have sq := (positive_step r xx aa).mp ⟨u,ss,de⟩
    rcases mem s (lg_radial r.2 aa) with ts|out
    · refine .inr ⟨?_,s,ts,(pp_between r ne aa sq).2⟩
      rintro ⟨b,t,v,bb,tt,dv,no⟩
      exact no (positive_step_unique r xx aa bb ss de tt dv ▸ ts)
    exact .inl ⟨a,s,u,aa,ss,de,out⟩
  rcases Release.search fin Fresh (fun d td => (split d td).imp id And.left)
      with ⟨d,td,a,s,u,aa,ss,de,out⟩|none
  · obtain ⟨ne,x,xx⟩ := data d td
    obtain ⟨es,sd⟩ := pp_between r ne aa ((positive_step r xx aa).mp ⟨u,ss,de⟩)
    exact ⟨d,a,s,u,(eq d).mpr td,aa,ss,de,es,sd,fun prev => out ((eq s).mp prev)⟩
  obtain ⟨k,sk⟩ := inh
  apply False.elim
  apply Release.no_cycle fin (fun x y => NormLess (Links K) e y x) (fun _ less => less.2 rfl)
    (fun _ _ _ l m => norm_strict_left p anc m ((norm_test p anc _ _).mp l.1))
    ⟨k,(eq k).mp sk⟩
  exact fun d td => ((split d td).resolve_left (none d td)).2

#print axioms pp_between
#print axioms pp_diag_batch
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

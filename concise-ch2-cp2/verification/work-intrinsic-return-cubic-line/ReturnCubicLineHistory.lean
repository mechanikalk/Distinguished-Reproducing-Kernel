import ReturnCubicLineCounter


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
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}

/-- A checklist of consequences to test together on one marked table.
    The history starts at its unit and eventually covers every finite batch. -/
def cu_history (K L : X → X → X → Prop) (e f o : X) (S : Nat → X → Prop) :=
  ReturnsAt K e f o ∧ rf_law (Links K) e o ∧ Start (Links K) e f o ∧
  rf_solution (Links K) e K L ∧ rf_observe (Links K) e K L ∧
  (∃ i, AxialPhase (Links K) e f o i) ∧
  (∀ a, Radial (Links K) e a → ∃ b, Times (Links K) e f b b a) ∧
  (∀ u, dg_uniform K u ↔ u=e) ∧ (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
  (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧ Expands K K ∧
  (∀ x, S 0 x ↔ x=e) ∧
  (∀ U : X → Prop, Batch U → ∃ m, ∀ n, m ≤ n → ∀ x, U x → S n x) ∧
  ∀ n, Batch (S n) ∧ cl_larger K (S n) (S (n+1)) ∧ nx_stage K L (S n) (S (n+1)) ∧
    ro_keep (Links K) (S n) (S (n+1))

theorem cu_without :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (S : Nat → X → Prop),
      cu_history K L e f o S ∧ ¬ cb_target K e := by
  obtain ⟨X,K,L,e,f,o,d,A,r,law,s,h,obs,add,no,squares,rest⟩ := cb_model
  refine ⟨X,K,L,e,f,o,A,⟨r,law,s,h,obs,cx_phase law s,squares,rest⟩,?_⟩
  rintro ⟨x,y,w,sum,hit⟩
  have p := r.spine
  have sw := (p.incidence.projective_plus p.moves _ _ _).mp sum
  have eq := (Seed.moves p.incidence p.moves).single p.origin sw add
  exact no x y (eq ▸ hit)

/-- The same unit and schedule work throughout the checklist. -/
theorem cu_run (r : ReturnsAt K e f o)
    (heat : ∀ x, ∃ w, Temperature.Response K e f x 3 2 w)
    (asym : ∃ x y a b, K x y a ∧ K y x b ∧ a≠b)
    {put : Nat → X} (idx : X → Nat) (back : ∀ x, put (idx x)=x) :
    ∃ S, cu_history K (Dual (Links K) e false) e f o S := by
  have joint := (positive_selection r).mpr ((ordered_thermal_iff r).mp ⟨fun x _ => heat x,asym⟩)
  have full := (cl_iff r).mpr ((script_sign_history_iff r).mpr joint)
  have law := rf_law_iff.mpr ((ev_rebuilt r).2.2.mpr full)
  obtain ⟨p,anc,ab,k⟩ := geometry r
  have st := start_iff.mpr ((commute_presents p).mpr ⟨anc,(commute_abelian p).mpr ab⟩)
  have squares := (ev_square_iff p ab).mp (rf_forward law).2
  have j := tn_direct law
  have adm := rf_exist.mpr ⟨_,_,_,j⟩
  obtain ⟨axis,unit,_⟩ := (rf_selection adm).mp j
  obtain ⟨A,start,cover,grow⟩ := ro_run (nx_partner r) idx back (ro_invariant r full)
  exact ⟨A,r,law,st,
    (rf_selection adm).mpr ⟨axis,unit,k,fun _ _ _ => Iff.rfl⟩,
    (rf_seen (rf_forward law).1).mpr ⟨k,fun _ _ _ => Iff.rfl⟩,
    cx_phase law st,squares,dg_uniform_iff r,heat,fun _ _ => Temperature.sharp r,
    (Release.reflects (datum_full r.datum)).1,start,cover,grow⟩

#print axioms cu_history
#print axioms cu_without
#print axioms cu_run
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

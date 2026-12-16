import SignedDiagSelect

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
open NativeIncidencePlane (Power)

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- A test on incidence before choosing any power. Each nonzero
    negative diagonal must be reached by two applications of one
    leg. Its action commutes with every symmetry of probe readings. -/
def sd_probe_repeat (Q : X → X → Prop) (e : X) :=
  ∀ x a, Projective.form Q e false x x a → ¬ Origin Q a →
    ∃ M N z, Covers M ∧ Covers N ∧
      (∀ D, ProbeSymmetry Q D → ∀ {x u v i j}, M x u → D x v → D u i → M v j →
         SameRow Q i j) ∧
      (∀ {x y u v}, M x u → N y v → (Q x y ↔ Q u v)) ∧ M e z ∧ M z a

theorem sd_raw_pair (r : ReturnsAt K e f o) (eq : Equivalent Q (Links K)) :
    LinkedPair K M N ↔ Covers M ∧ Covers N ∧
      (∀ D, ProbeSymmetry Q D → ∀ {x u v i j}, M x u → D x v → D u i → M v j →
        SameRow Q i j) ∧
      (∀ {x y u v}, M x u → N y v → (Q x y ↔ Q u v)) := by
  apply (sd_conserve_iff r).trans
  constructor
  · rintro ⟨cm,cn,sym,keep⟩
    refine ⟨cm,cn,?_,fun a b => (eq _ _).trans ((keep a b).trans (eq _ _).symm)⟩
    intro D g x u v i j xu xv ui vj y
    have tr := (r.source.transport_probes D).mpr
      ⟨g.1,g.2.1,fun a b => probes_under eq (g.2.2 a b)⟩
    exact (eq _ _).trans ((sd_commute_rows r (sym D tr xu xv ui vj) y).trans (eq _ _).symm)
  rintro ⟨cm,cn,sym,keep⟩
  refine ⟨cm,cn,?_,fun a b => (eq _ _).symm.trans ((keep a b).trans (eq _ _))⟩
  intro D tr x u v i j xu xv ui vj y d
  have g := (r.source.transport_probes D).mp tr
  have row := sym D ⟨g.1,g.2.1,fun a b => probes_under eq.reverse (g.2.2 a b)⟩ xu xv ui vj
  exact r.rows.2.2 (show SameRow (Links K) i j from fun t =>
    (eq _ _).symm.trans ((row t).trans (eq _ _)))
    (show SameRow (Links K) y y from fun _ => Iff.rfl) d

theorem sd_raw_history (r : ReturnsAt K e f o) (eq : Equivalent Q (Links K)) :
    sd_probe_repeat Q e ↔ script_sign_history K := by
  have p := r.spine
  constructor
  · intro test
    apply (sd_radius_history r).mpr
    intro h a sn gap
    have sum := (p.incidence.projective_plus p.moves _ _ _).mpr gap
    rcases p.split sum.2.1 with zero|na
    · obtain rfl := p.pin zero
      exact ⟨_,p.times_zero_left sum.2.1⟩
    obtain ⟨x,y,xy,norm⟩ := sn
    have cell : Projective.form (Links K) e false x x a :=
      ⟨h,line_pair p xy.radial xy norm,sum⟩
    obtain ⟨M,N,z,cm,cn,sym,keep,ez,za⟩ :=
      test x a ((eq.form e false _ _ _).mpr cell) (fun u => na ((eq.origin _).mp u))
    exact ⟨z,contact_label_square r ((sd_raw_pair r eq).mpr ⟨cm,cn,sym,keep⟩) ez za⟩
  intro hist x a cell na
  obtain ⟨b,_,gap⟩ := (eq.form e false _ _ _).mp cell
  have ra := (show Projective.plus (Links K) e b a e from gap).2.1
  obtain ⟨N,n⟩ := script_sign_linked_scale r ra (fun u => na ((eq.origin _).mpr u))
  obtain ⟨M,T,z,m,ez,za⟩ := (script_sign_one_iff r p.unit).mp
    ((script_sign_history_iff r).mp hist) a ⟨_,N,n,ordered_central_mark p ra⟩
  obtain ⟨cm,cn,sym,keep⟩ := (sd_raw_pair r eq).mp m
  exact ⟨M,T,z,cm,cn,sym,keep,ez,za⟩

theorem sd_raw_iff (st : Start Q e f o) :
    sd_probe_repeat Q e ↔ contact_repeat Q := by
  obtain ⟨r,eq⟩ := tests_return (dual_tests_start.mpr st)
  exact (sd_raw_history r eq).trans (contact_incidence r eq).symm

/-- The signed pair and the least compact table are conclusions. -/
theorem sd_raw_build (st : Start Q e f o) (test : sd_probe_repeat Q e) :
    let A := Dual Q e true
    let B := Dual Q e false
    Partners A B e f o ∧ Equivalent Q (Links A) ∧ ReturnsAt A e f o ∧
    script_sign_history A ∧ sd_reproduce A B ∧ contact_least Q A e f o ∧
    (∀ L, contact_least Q L e f o → Agree L A) := by
  obtain ⟨du,eq,r,h,l,u⟩ := contact_construct st ((sd_raw_iff st).mp test)
  exact ⟨du,eq,r,h,(sd_conserve_history du).mpr h,l,u⟩

#print axioms sd_probe_repeat
#print axioms sd_raw_pair
#print axioms sd_raw_history
#print axioms sd_raw_iff
#print axioms sd_raw_build
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

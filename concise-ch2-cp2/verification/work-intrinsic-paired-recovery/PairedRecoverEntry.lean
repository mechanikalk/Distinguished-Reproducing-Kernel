import PairedRecoverHeat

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

/-- On a returned table the observed midpoints coincide exactly
    with the orthogonal outputs, including both orientations. -/
theorem pr_trial_outputs (r : ReturnsAt K e f o) :
    (∃ a, pr_trial (Links K) e z a ∧ Links K e a) ↔ ∃ k, Cycle.OrthogonalOutputs K z k := by
  have p := r.spine
  constructor
  · rintro ⟨a,t,hit⟩
    obtain ⟨_,anc,ab,_⟩ := geometry r
    have sq := pr_trial_square p t
    obtain ⟨b,zero,sg⟩ := (anchor_edge p.incidence p.moves anc (product_axis sq)).mp hit
    obtain rfl := p.pin zero
    obtain ⟨k,adj,unit⟩ := script_sign_unit_root p ab sq (antipode_unit p sg)
    have ka := ab (p.associate sq unit (p.unit_right adj.radial))
    have sign := (Seed.moves p.incidence p.moves).commute p.origin
      (p.left_dist sg (p.unit_right adj.1) ka (p.times_zero_right adj.1))
    exact ⟨k,(Cycle.output_iff r).mpr ⟨adj,unit,sign⟩⟩
  rintro ⟨k,out⟩
  obtain ⟨adj,unit,_⟩ := (Cycle.output_iff r).mp out
  have nz := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr unit) p.unit).1
  obtain ⟨N,m⟩ := script_sign_linked_scale r adj.radial nz
  obtain ⟨T,a,g,ez,za,hit⟩ := contact_phase_write r out
  exact ⟨a,⟨_,N,⟨m.1.1,m.1.2.1⟩,m.2.1,fun xu yv => r.source.paired_probes m xu yv,
    ⟨adj.radial,T,z,g,ez,ez,fun _ => Iff.rfl⟩,⟨adj.radial,T,a,g,ez,za,fun _ => Iff.rfl⟩⟩,
    p.symmetric hit⟩

theorem pr_two_intermediates (r : ReturnsAt K e f o) (t : pr_trial (Links K) e z a)
    (hit : Links K e a) :
    ∃ k, z ≠ k ∧ Adjoint (Links K) e f z k ∧ Plus (Links K) e f z k o ∧
      ∀ x, (∃ d, pr_trial (Links K) e x d ∧ Links K e d) ↔ x=z ∨ x=k := by
  obtain ⟨k,out⟩ := (pr_trial_outputs r).mp ⟨_,t,hit⟩
  obtain ⟨adj,_,neg⟩ := (Cycle.output_iff r).mp out
  obtain ⟨ne,two⟩ := Cycle.orientations r out
  exact ⟨k,ne,adj,neg,fun x => (pr_trial_outputs r).trans (two x)⟩

/-- At a normalized mark, one trial suffices. The phase represents
    the observed intermediate point. It works on every direction. -/
theorem pr_trial_operators (r : ReturnsAt K e f o) (t : pr_trial (Links K) e z a)
    (hit : Links K e a) :
    let p := r.spine
    ∃ i : polar_code_carrier (Links K) e, i.val z ∧ ordered_phase p i ∧ ordered_products p (ordered_scale p i) ∧
      ∀ v, let B := ordered_boost p v
        let C := ordered_compact p (ordered_scale p i v)
        (∀ x y, joint_read p false x (B x) y (B y)) ∧
        (∀ x y, joint_read p true x (C x) y (C y)) ∧
        (∀ x, ordered_eq3 (C x) (ordered_act p i (B x))) ∧
        (¬ ordered_eq2 v (polar_code_zero p,polar_code_zero p) →
          joint_trace p (fun x y => y=B x) (fun x y => y=C x)) := by
  intro p
  obtain ⟨k,out⟩ := (pr_trial_outputs r).mp ⟨_,t,hit⟩
  obtain ⟨adj,_,sign⟩ := (Cycle.output_iff r).mp out
  have here : (polar_code_of z adj.radial).val z := rfl
  have ph := (ordered_phase_read r here ((polar_code_neg_read p here).mpr sign)).mpr
    out
  have scale := fun v => (ordered_pair (Links K) e).refl (ordered_scale p (polar_code_of z adj.radial) v)
  exact ⟨_,here,ph,ordered_words r ph scale,fun v =>
    ⟨joint_realize r false v,joint_realize r true _,ordered_rotate r ph.1 (scale v),
      fun live => joint_trace_build r live ph⟩⟩

/-- The two operators and their shared trace are obtained from
    incidence. In particular no trace, phase or adjoint is supplied. -/
theorem pr_operators (d : pr_basis Q e f o) :
    ∃ b c, let K := Dual Q b true
      let L := Dual Q b false
      let A := polar_code_carrier (Links K) b
      let Y := A × A × A
      Partners K L b c o ∧ Equivalent Q (Links K) ∧
      ∃ r : ReturnsAt K b c o, let p := r.spine
        ∃ (B C : Y → Y → Prop) (v : A × A) (i : A), (∀ x, ∃ y, B x y) ∧ (∀ x, ∃ y, C x y) ∧
          sd_axis_checks p false B ∧ sd_axis_checks p true C ∧ joint_trace p B C ∧
          (∀ x a y t, B x a → B y t → joint_read p false x a y t) ∧
          (∀ x a y t, C x a → C y t → joint_read p true x a y t) ∧
          ¬ ordered_eq2 v (polar_code_zero p,polar_code_zero p) ∧ ordered_phase p i ∧
          (∀ x y, B x y → ordered_eq3 y (ordered_boost p v x)) ∧
          (∀ x y, C x y → ordered_eq3 y (ordered_act p i (ordered_boost p v x))) ∧
          ordered_products p (ordered_scale p i) := by
  obtain ⟨b,c,_,_,du,eq,r,h,_⟩ := pr_build d
  obtain ⟨B,C,t,u,p,q,tr⟩ := (sd_cycle_iff r).mp ((script_sign_classify r).mp h).1
  obtain ⟨hb,hc,v,i,live,phase,bv,cv,prod,_⟩ := sd_cycle_recover r t u p q tr
  exact ⟨b,c,du,eq,r,B,C,v,i,t,u,p,q,tr,hb,hc,live,phase,bv,cv,prod⟩

/-- At the recovered mark, the new conditions and the previous
    frame conditions all hold and can be read at every finite depth. -/
theorem pr_record (d : pr_basis Q e f o) :
    ∃ b c, let K := Dual Q b true
      ReturnsAt K b c o ∧ Equivalent Q (Links K) ∧
      ∀ n : Nat, let R := fold_record K n
        R (pr_basis Q e f o) ∧ R (pr_basis Q b c o) ∧
        R (WeakPivotMoves Q e o) ∧ R (Commute Q) ∧ R (ContactUnit Q b) ∧
        R (Start Q b c o) ∧ R (script_sign_history K) ∧
        R (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P) := by
  obtain ⟨sk,com,rep,_⟩ := pr_frame d
  obtain ⟨b,c,_,st,_,eq,r,h,_⟩ := pr_build d
  refine ⟨b,c,r,eq,?_⟩
  intro n
  have put := fold_write r n
  exact ⟨put _ d,put _ (pr_necessary st rep),put _ sk.move,put _ com,
    put _ st.2.2,put _ st,put _ h,(fold_rules r n).1⟩

/-- Hitting one pencil by these paired motions is equivalent to
    full finite history on a returned table. -/
theorem pr_returned (r : ReturnsAt K e f o) :
    pr_repeat (Links K) e ↔ script_sign_history K :=
  ⟨fun t => contact_repeat_roots r (pr_local r.spine t),
    fun h => pr_unmarked_test r (fun _ _ => Iff.rfl) h r.spine.unit⟩

theorem pr_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e f o : X),
      pr_basis Q e f o ∧ Start Q e f o ∧
      (∀ x, ¬ Origin Q x → pr_repeat Q x) ∧
      (∀ n : Nat, fold_record (Dual Q e true) n (pr_basis Q e f o)) := by
  obtain ⟨X,K,e,f,o,_,_,law,h,_⟩ := joint_exists
  have st := dual_tests_start.mp law.source.diagonal.tests
  have rep := (contact_incidence law (fun _ _ => Iff.rfl)).mpr h
  have d := pr_necessary st rep
  obtain ⟨_,_,r,_,_⟩ := contact_construct st rep
  exact ⟨X,Links K,e,f,o,d,st,fun _ => pr_unmarked_test law (fun _ _ => Iff.rfl) h,
    fun n => fold_write r n _ d⟩

#print axioms pr_trial_outputs
#print axioms pr_two_intermediates
#print axioms pr_trial_operators
#print axioms pr_operators
#print axioms pr_record
#print axioms pr_returned
#print axioms pr_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

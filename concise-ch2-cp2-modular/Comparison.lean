import Reconstruction
import Rows

run_cmd ProofLoader.load "Comparison"

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {e o f i : X}
variable {K L : X → X → X → Prop}

/-- On thin rows the chart in uc_plane can be built on the original names. -/
theorem hs_compact_chart (g : uc_base Q e o M) (thin : Thin Q) :
    ∃ i, Spine Q e i o ∧ Anchor Q e := by
  have sym := g.1
  have st := uc_stage g
  have zero := st.2.1
  have ne := ex_live_e sym g.2.1
  have ax := co_axes st
  have s := sx_graph sym zero ne
  have ret := (uc_initial g).1
  have turns := g.2.2.2
  have turn := turns.1
  have move := uc_step g
  have step := gr_turn_step sym zero move turn ax ret
  have test := tr_resolve sym zero move
  obtain ⟨j,U,ej,br,je,trial⟩ := turns.2
  have nj : ¬ Origin Q j := fun h => ne ((br.origin je).mp h)
  have r := mt_probes st br trial
  have rot := gr_orient s turn
  have reach := sc_reach sym zero ne step ret s ax rot test nj ej
  obtain ⟨N,a,m,ao,oe,ae,keep⟩ := step
  have sl : Slide Q j N := ⟨m,fun {x y} => keep j ej nj x y⟩
  exact gr_spine sym zero thin s ax rot sl oe ao ae reach
    ⟨e,U,r,je,⟨e,.inl rfl,fun _ => Iff.rfl⟩⟩

/-- Identify the selected compact entries with the projective cubic.
    The product comparison supplies commutativity on the recovered chart. -/
theorem hs_compact_projective (w : rw_marked Q e o f M D P)
    (pin : DistinctAxis Q e) (off : ¬ Q e e) (thin : Thin Q)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) :
    ∃ j, Start Q e j o ∧ Agree K (Dual Q e true) := by
  have ls := rw_restore w pin
  have base := ls_base ls
  have oc := cpx_marked.mp ⟨base,ls_recur base ls.2.2.2.2.2.2.2⟩
  have g := (cf_cases (oc_forward oc)).resolve_right (fun h => off h.1)
  obtain ⟨j,p,anc⟩ := hs_compact_chart g thin
  have ab : Abelian Q e j := by
    intro x y z h
    obtain ⟨rx,ry⟩ := product_axes h
    exact (tx_product w p rx).mp (ah_reverse w (rw_align ry) ((tx_product w p ry).mpr h))
  have st : Start Q e j o := by
    obtain ⟨_,_,z,_,neg,hit⟩ := anc
    exact ⟨weak_sketch_iff.mpr p,(commute_abelian p).mpr ab,
      (contact_iff p).mpr ⟨_,_,z,neg,hit⟩⟩
  have read {x y z : X} (h : Dual Q e true x y z) : ac_compact Q e o x y z := by
    obtain ⟨a,⟨t,val,add⟩,cube⟩ := h
    obtain ⟨u,aa,au⟩ := tmh_cube w p cube
    exact ⟨t,(ab_value w pin).mpr ((ent_pairing g).mpr val),a,u,add.2.2.2,aa,au⟩
  refine ⟨j,st,?_⟩
  intro x y z
  apply (k x y z).trans
  refine ⟨?_,read⟩
  intro val
  obtain ⟨u,ru,t,_⟩ := Polar.dual_value p anc ab true x y
  have zu := pin ru (ac_compact_unique w val (read t))
  exact zu.symm ▸ t

/-- The marked datum for the given table uses its actual directed edges. -/
theorem hs_compact_datum (s : rax_solution Q e K L) (pin : DistinctAxis Q e)
    (thin : Thin (Links K)) : ∃ j a, Datum K e j a := by
  obtain ⟨sol,dist,_⟩ := hs_exact_decode s pin (Links K) (.inl (fun _ _ => Iff.rfl))
  obtain ⟨a,b,N,H,R,w,k,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨j,st,ag⟩ := hs_compact_projective w dist (hs_face_order s).1 thin k
  have test := dual_tests_start.mpr st
  have edge : Equivalent (Links K) (KernelEdges K) := by
    intro x y
    exact ((tests_reconstruct test).both.1 x y).trans
      ⟨au_edges (fun u v t => (ag u v t).symm),au_edges ag⟩
  exact ⟨j,a,dual_tests_datum.mpr ⟨move_tests test edge,
    fun x y z => (ag x y z).trans (edge.dual e true x y z)⟩⟩

/-- Every productive comparison returns exactly the selected entries.
    A reply exists and can itself be used for the next comparison. -/
theorem hs_compact_replies (s : rax_solution Q e K L) (pin : DistinctAxis Q e)
    (thin : Thin (Links K)) :
    WholeComparison K ∧ (∃ U, FullReply K U) ∧
    ∀ U, FullReply K U → Agree K U ∧ rax_solution Q e U L ∧ WholeComparison U := by
  obtain ⟨j,a,d⟩ := hs_compact_datum s pin thin
  have whole := datum_full d
  refine ⟨whole,⟨_,e,j,a,datum_trial d,datum_productive d,rfl⟩,?_⟩
  intro U reply
  have ag := MatchesAll.same whole reply
  have sol : rax_solution Q e U L :=
    hs_replace_tables s (fun x y z => (ag x y z).symm) (fun _ _ _ => Iff.rfl)
  have link := au_links ag
  have t : Thin (Links U) := fun {_ _} row =>
    thin (fun z => (link _ z).trans ((row z).trans (link _ z).symm))
  obtain ⟨_,_,du⟩ := hs_compact_datum sol pin t
  exact ⟨ag,sol,datum_full du⟩

/-- Every trial reads the original unit, including a trial which
    fails to be productive. No equality of units is postulated. -/
theorem hs_trial_unit (s : rax_solution Q e K L) (pin : DistinctAxis Q e)
    {a b c : X} (w : Trial K a b c) : a=e :=
  ((hs_exact_units s pin).1 a).mp ⟨c,w.1⟩

/-- The precise obstruction on the original names. Thinness says
    that two names with identical contact rows cannot be unequal. -/
theorem hs_productive_iff (s : rax_solution Q e K L) (pin : DistinctAxis Q e) :
    (∃ U, FullReply K U) ↔ Thin (Links K) := by
  refine ⟨?_,fun thin => (hs_compact_replies s pin thin).2.1⟩
  rintro ⟨_,a,b,c,w,prod,_⟩
  have eq := hs_trial_unit s pin w
  subst a
  obtain ⟨sol,_,_⟩ := hs_exact_decode s pin (Links K) (.inl (fun _ _ => Iff.rfl))
  obtain ⟨_,_,_,_,_,m,_,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨_,_,_,_,_,_,_,_,_,stop,_⟩ := prod
  intro x y row
  exact stop_thin (kp_rows w (pmx_live m.1 (ra_step m))) stop row

/-- A relation with separated rows carries the compact comparison
    on the same names, in either input orientation. -/
theorem hs_compact_thin (s : rax_solution Q e K L)
    (sep : ∀ a b, SameRow Q a b → a=b) : Thin (Links K) := by
  obtain ⟨a,b,N,H,R,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  intro x y row ne
  apply ne
  apply sep
  rcases au_pair w k l with ⟨r,_⟩|⟨_,r⟩
  · exact fun z => (r x z).trans ((row z).trans (r y z).symm)
  apply (mi_rows w.1 (an_map w).1).mp
  exact fun z => (r x z).trans ((row z).trans (r y z).symm)

/-- Passing to occupied rows discharges thinness even with aliases
    in the original input. The bridge carries both tables. -/
theorem hs_occupied_comparison (s : rax_solution Q e K L) (pin : DistinctAxis Q e) :
    ∃ (Y : Type) (W : Y → Y → Prop) (F : X → Y → Prop) (i : Y) (U V : Y → Y → Y → Prop),
      Bridge Q W F ∧ F e i ∧ (∀ a b, SameRow W a b → a=b) ∧
      ir_carry F K U ∧ ir_carry F L V ∧ rax_solution W i U V ∧
      WholeComparison U ∧ (∃ T, FullReply U T) ∧
      ∀ T, FullReply U T → Agree U T ∧ rax_solution W i T V ∧ WholeComparison T := by
  obtain ⟨Y,W,F,j,U,V,d,ej,sep,k,l,sol⟩ := hs_occupied s pin
  exact ⟨Y,W,F,j,U,V,d,ej,sep,k,l,sol,
    hs_compact_replies sol (fun {_ _} _ row => sep _ _ row) (hs_compact_thin sol sep)⟩

#print axioms hs_compact_chart
#print axioms hs_compact_projective
#print axioms hs_compact_datum
#print axioms hs_compact_replies
#print axioms hs_trial_unit
#print axioms hs_productive_iff
#print axioms hs_compact_thin
#print axioms hs_occupied_comparison
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

import RecordLaw
import LabelDecoder
import MatchDeletion

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R M D P M' D' P' : X → X → Prop}
variable {K L K' L' : X → X → X → Prop} {e o f i p g : X}

theorem record_compare (w : rw_marked Q e o f M D P) (ee : Q e e)
    (s : rax_solution Q e K L)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (decode : LabelDecoding Q e o K L)
    (w' : rw_marked R i p g M' D' P') (ii : R i i)
    (s' : rax_solution R i K' L')
    (kc' : ∀ x y z, K' x y z ↔ ac_compact R i p x y z)
    (lp' : ∀ x y z, L' x y z ↔ ac_partner R i p x y z)
    (decode' : LabelDecoding R i p K' L') :
    RecordComparison Q e o K L R i p K' L' := by
  unfold RecordComparison
  intro F G T V T₂ V₂ marks tables full second
  have back : full → marks ∧ tables := by
    intro h
    obtain ⟨q,u⟩ := record_read w ee s kc lp
    obtain ⟨r,v⟩ := record_read w' ii s' kc' lp'
    obtain ⟨eq,ei,_,both⟩ := thermal_full_record_compare s q u s' r v h
    exact ⟨⟨eq,ei⟩,both⟩
  have direct : tables → (∀ U v, MatchedRows Q e o K L U v ↔ MatchedRows R i p K' L' U v) ∧
      (∀ U z, F U z ↔ G U z) ∧ second ∧ full := by
    rintro ⟨k,l⟩
    obtain ⟨matched,ops⟩ :=
      record_operators (match_orbit_law w s kc lp) (match_orbit_law w' s' kc' lp') k l
    have u := record_unit_names s s' k
    have one := record_step ops u
    have two := record_step ops one
    obtain ⟨a,b,c⟩ := thermal_pair_least w ee kc lp
    obtain ⟨a',b',c'⟩ := thermal_pair_least w' ii kc' lp'
    have left := c _ ⟨i,a'⟩ (fun z h => (b' z).mp ((ops _ z).mp h))
    have right := c' _ ⟨e,a⟩ (fun z h => (b z).mp ((ops _ z).mpr h))
    exact ⟨matched,ops,record_transfer ops two,
      record_transfer ops (fun z => ⟨left z,right z⟩)⟩
  have first : marks → tables := fun h => thermal_same_mark_compare s s' h.1 h.2
  have cut : second → marks := by
    intro h
    obtain ⟨unit,_,⟨a,pa⟩,_⟩ := record_second_read w ee kc lp
    have unit' := (record_second_read w' ii kc' lp').1
    have pa' : TraceOnlyPair V₂ a := by
      obtain ⟨⟨x,y,hit⟩,no⟩ := pa
      exact ⟨⟨x,y,(h _ _ _).mp hit⟩,fun t u => no t ((h _ _ _).mpr u)⟩
    let B := fun x y => T₂ x y a
    have q := decode (F (F (SameRow Q e))) a pa B (fun _ _ => Iff.rfl)
    have r := decode' (G (G (SameRow R i))) a pa' B (fun x y => h x y a)
    exact ⟨fun x y => (q x y).trans (r x y).symm,
      (unit i).mp (fun x => (h x x i).mpr ((unit' i).mpr am_refl x))⟩
  refine ⟨⟨first,
    fun h => (back (direct h).2.2.2).1⟩,⟨fun h => (direct h).2.2.2,fun h => (back h).2⟩,
    ⟨cut,fun h => (direct (first h)).2.2.1⟩,?_,?_⟩
  · intro h
    obtain ⟨a,b,c,_⟩ := direct (back h).2
    exact ⟨a,b,c⟩
  intro h
  obtain ⟨unit,zero,⟨a,pa⟩,cross⟩ := record_second_read w ee kc lp
  obtain ⟨unit',zero',_,cross'⟩ := record_second_read w' ii kc' lp'
  have common : ∀ z, (∀ x, T₂ x x z) ↔ (∀ x, V₂ x x z) := fun z =>
    ⟨fun b x => (h x x z).mp (b x),fun b x => (h x x z).mpr (b x)⟩
  have transport : ∀ k, TraceOnlyPair T₂ k → TraceOnlyPair V₂ k := by
    rintro k ⟨⟨x,y,hit⟩,no⟩
    exact ⟨⟨x,y,(h _ _ _).mp hit⟩,fun t u => no t ((h _ _ _).mpr u)⟩
  refine ⟨fun z => (unit z).symm.trans ((common z).trans (unit' z)),?_,
    ⟨a,pa,transport a pa⟩,?_⟩
  · intro z
    apply (zero z).symm.trans
    apply Iff.trans _ (zero' z)
    exact ⟨fun a t b => (common t).mp (a t ((h _ _ _).mpr b)),
      fun a t b => (common t).mpr (a t ((h _ _ _).mp b))⟩
  exact fun k pk x y => (cross k pk x y).symm.trans
    ((h x y k).trans (cross' k (transport k pk) x y))

/-- All comparisons take place on the original positions. The second
presentation ranges over every solution at a self-related position.
polar_recover supplies its datum, and polar_select supplies solutions for
every datum. Neither its unit nor its contact relation is fixed in advance. -/
def RecordLaws (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  MatchOrbitLaw Q e o K L ∧ MatchSingletonTest Q e o K L ∧
  MatchDeletionLaw Q e o K L ∧ LabelFibreLaw Q e o K L ∧ LabelAxisLaw Q e o K L ∧
  LabelAgreementLaw Q e o K L ∧ LabelDecoding Q e o K L ∧
  ∀ (R : X → X → Prop) i K' L', R i i → rax_solution R i K' L' →
    ∃ p, Origin R p ∧ RecordComparison Q e o K L R i p K' L'

theorem record_return_from_datum (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L,
      Origin Q o ∧ rax_solution Q e K L ∧ RecordLaws Q e o K L ∧
        hs_member K L (RecordLaws Q e o K L) := by
  obtain ⟨mark,all⟩ := polar_select given
  refine ⟨mark,?_⟩
  intro e ee
  have tables : ∃ K L, rax_solution Q e K L := ⟨_,_,(all e ee).1⟩
  obtain ⟨K,L,s⟩ := tables
  obtain ⟨o,f,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp s)
  suffices h : RecordLaws Q e o K L from
    ⟨o,K,L,ra_origin w,s,h,(hs_member_rule s _).mp h⟩
  have fib := label_fibre_law w ee kc lp
  have axis := label_axis_law w fib
  have agree := label_agreement_law w fib axis
  have decoder := label_decoding w ee fib agree
  refine ⟨match_orbit_law w s kc lp,thermal_match_singleton_test w ee kc lp,
    match_deletion_law w kc lp,fib,axis,agree,decoder,?_⟩
  intro R i K' L' ii s'
  obtain ⟨p,g,_,_,_,w',kc',lp'⟩ := au_criterion.mp (rax_solution_iff.mp s')
  have fib' := label_fibre_law w' ii kc' lp'
  have agree' := label_agreement_law w' fib' (label_axis_law w' fib')
  exact ⟨p,ra_origin w',record_compare w ee s kc lp decoder w' ii s' kc' lp'
    (label_decoding w' ii fib' agree')⟩

theorem record_return_witness :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ RecordLaws Q e o K L := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,zero,s,h,_⟩ :=
    (record_return_from_datum (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,ee,zero,s,h⟩

#print axioms record_return_from_datum
#print axioms record_return_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

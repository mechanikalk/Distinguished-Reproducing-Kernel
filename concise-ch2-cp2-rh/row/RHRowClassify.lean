import RHRowReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- Lift agreement of row partitions on a single face. The common
    four-comparison formula uses only the original point names. -/
theorem row_lift (a : hs_face K) (b : hs_face U)
    (same : ∀ x y p, (∃ z, K x y z ∧ K x p z) ↔ ∃ z, U x y z ∧ U x p z)
    (x y u v : X) :
    (∃ z, K x y z ∧ K u v z) ↔ ∃ z, U x y z ∧ U u v z := by
  let W (x y p : X) := ∃ z, K x y z ∧ K x p z
  exact (row_complete (U:=W) a (fun _ _ _ => Iff.rfl) x y u v).symm.trans
    (row_complete b same x y u v)

/-- No compact face can have the same row partitions as a partner,
    even when the two proposed sources are unrelated. -/
theorem row_distinct (s : rax_solution Q e K L) (t : rax_solution R i U V) :
    ¬ (∀ x y p, (∃ z, K x y z ∧ K x p z) ↔ ∃ z, V x y z ∧ V x p z) := by
  intro same
  have a := (hs_face_of s).1
  have b := (hs_face_of t).2
  have d := anchor_links a b (row_lift a b same)
  have ii := (d i i).mpr (hs_face_order t).2
  obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp (hs_both_inputs s).1)
  exact (hs_face_order s).1 ((ap_contact ((un_level w).mpr (.inl ii))).mp ii)

/-- No datum hypothesis on the rival relation. Sharing the rows
    of one face in a solution forces both the rival datum and the
    full family of observations for every unit, in both directions. -/
theorem row_classify (h : Concise.ContactInput.datum Q) :
    ∃ e K L, rax_solution Q e K L ∧
    (∀ R : X → X → Prop,
      let same (F G : X → X → X → Prop) :=
        ∀ x y p, (∃ z, F x y z ∧ F x p z) ↔ ∃ z, G x y z ∧ G x p z
      let overlap := ∃ i U V, rax_solution R i U V ∧ (same K U ∨ same L V)
      (overlap ↔ Equivalent R (Links K) ∨ Equivalent R (Links L)) ∧
      (overlap ↔ Concise.ContactInput.datum R ∧ ∀ i U V,
        (ContactLevel Q i i ∧ Concise.ContactInput.observe Q i U V) ↔
        (ContactLevel R i i ∧ Concise.ContactInput.observe R i U V)) ∧
      (overlap → ∀ i U V, rax_solution R i U V → same K U ∧ same L V)) := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  refine ⟨e,K,L,s,?_⟩
  intro R same overlap
  have links : overlap ↔ Equivalent R (Links K) ∨ Equivalent R (Links L) := by
    constructor
    · rintro ⟨i,U,V,t,agree⟩
      obtain ⟨k,l⟩ := hs_face_of s
      obtain ⟨u,v⟩ := hs_face_of t
      exact (anchor_rival s t).mp (agree.imp (row_lift k u) (row_lift l v))
    exact fun side => ⟨e,K,L,(hs_input_faces s).mpr side,.inl (fun _ _ _ => Iff.rfl)⟩
  refine ⟨links,⟨?_,?_⟩,?_⟩
  · intro equal
    obtain ⟨back,_,datum⟩ := hs_exact_decode s pin R (links.mp equal)
    exact ⟨datum,fun i U V => ((anchor_admit h).2 i U V).symm.trans
      ((shear_shared s back i U V).trans ((anchor_admit datum).2 i U V))⟩
  · rintro ⟨datum,all⟩
    exact links.mpr ((hs_input_faces s).mp (((anchor_admit datum).2 e K L).mpr
      ((all e K L).mp (((anchor_admit h).2 e K L).mp s))))
  intro equal i U V t
  obtain ⟨first,second⟩ := anchor_repeat ((hs_input_faces s).mpr (links.mp equal)) t
  exact ⟨fun x y p => first x y x p,fun x y p => second x y x p⟩

/-- A closed instance with two distinguishable partitions and attained
    four-step distances. The general proofs above do not use this model. -/
theorem row_instance :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      Concise.ContactInput.datum Q ∧ ContactLevel Q e e ∧ Concise.ContactInput.observe Q e K L ∧
      let A (x y p : X) := ∃ z, K x y z ∧ K x p z
      let B (x y p : X) := ∃ z, L x y z ∧ L x p z
      hs_member K L (Concise.ContactInput.datum (PatternContact (RowCompletion A)) ∧
        Concise.ContactInput.datum (PatternContact (RowCompletion B)) ∧
        ¬ (∀ x y p, A x y p ↔ B x y p) ∧
        ∃ n, (RowCompletion A e n n e ∧ ¬ RowThree A e n n e ∧ ¬ RowThree A n e e n) ∧
             (RowCompletion B e e n n ∧ ¬ RowThree B e e n n)) := by
  obtain ⟨X,Q,h⟩ := hs_direct_datum
  obtain ⟨e,K,L,r,c,d⟩ := row_depth h
  have s := ((anchor_admit h).2 e K L).mpr ⟨r,c⟩
  have sel := (row_selection h).2 e K L ⟨r,c⟩
  refine ⟨X,Q,e,K,L,h,r,c,?_⟩
  intro A B
  exact (hs_member_rule s _).mp
    ⟨(hs_member_read (sel A (.inl (fun _ _ _ => Iff.rfl)))).1,
     (hs_member_read (sel B (.inr (fun _ _ _ => Iff.rfl)))).1,row_distinct s s,d⟩

#print axioms row_lift
#print axioms row_distinct
#print axioms row_classify
#print axioms row_instance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

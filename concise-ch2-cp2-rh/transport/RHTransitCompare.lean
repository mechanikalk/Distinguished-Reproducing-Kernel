import RHTransitLink


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Matching both readings projects the two pairs to the very same pair. -/
theorem transit_meet (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (whole : WholeReading Q e) (tag : ∀ k x a, Q k e → (RawRead Q e k x a ↔
      Contact.A Q e a ∧ Contact.Agree Q k x a))
    (fi : Q f i) (off : ∀ t, Contact.A Q e t → ¬ Q f t)
    (de : Q d e) (ke : Q k e) (tp : Contact.Agree Q f t p) (xy : Contact.Agree Q f x y)
    (dt : Contact.Match Q d t k x) (dp : Contact.Match Q d p k y) :
    ProjectionLink Q e t p x y := by
  obtain ⟨run,total⟩ := (raw_whole sym ee).mp whole
  obtain ⟨a,ta⟩ := total d t
  obtain ⟨b,pb⟩ := total d p
  have xa := raw_of_match sym ee run ta.1 (raw_chain (raw_flip dt) ta.2.1)
  have yb := raw_of_match sym ee run pb.1 (raw_chain (raw_flip dp) pb.2.1)
  exact transit_join (transit_edge fi off de tp ta.1 pb.1
    ((tag d t a de).mp ta).2 ((tag d p b de).mp pb).2)
    (transit_rev (transit_edge fi off ke xy ta.1 pb.1
      ((tag k x a ke).mp xa).2 ((tag k y b ke).mp yb).2))

/-- Two linked pairs whose first readings match give the same answer
    to the contact test on their second readings. -/
theorem transit_answer (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (whole : WholeReading Q e) (tag : ∀ k x a, Q k e → (RawRead Q e k x a ↔
      Contact.A Q e a ∧ Contact.Agree Q k x a))
    (unit : ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b))
    (fi : Q f i) (off : ∀ t, Contact.A Q e t → ¬ Q f t)
    (de : Q d e) (ke : Q k e) (sq : Contact.Agree Q f s q) (xy : Contact.Agree Q f x y)
    (ds : Contact.Match Q d s k x) (link : ProjectionLink Q e s q x y) :
    Q d q ↔ Q k y := by
  obtain ⟨run,total⟩ := (raw_whole sym ee).mp whole
  obtain ⟨a,sa⟩ := total d s
  obtain ⟨b,qb⟩ := total d q
  obtain ⟨c,yc⟩ := total k y
  have xa := raw_of_match sym ee run sa.1 (raw_chain (raw_flip ds) sa.2.1)
  have left := transit_edge fi off de sq sa.1 qb.1
    ((tag d s a de).mp sa).2 ((tag d q b de).mp qb).2
  have right := transit_edge fi off ke xy sa.1 yc.1
    ((tag k x a ke).mp xa).2 ((tag k y c ke).mp yc).2
  have ans := transit_contact unit sa.1 qb.1 yc.1
    (transit_join (transit_rev left) (transit_join link right))
  have id := repeat_paired.mpr (sc_refl Q)
  exact (qb.2.1 Eq Eq id d e rfl rfl).trans (ans.trans (yc.2.1 Eq Eq id k e rfl rfl).symm)

/-- The three pairs can be linked in either order. Only one contact
    on the fourth corner is requested in this intermediate result. -/
theorem transit_bit (back : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a))
    (unit : ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b)) :
    ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d l k t p s q x y, Q d e → Q l e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t l x → Contact.Match Q d s k x →
      Contact.Match Q d p l y → (Q d q ↔ Q k y) := by
  obtain ⟨cells,_,quiet,_⟩ := table_recover back
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  have tag := finish_tag cells quiet
  intro f i fi off d l k t p s q x y de le ke tp sq xy ts pq dt ds dp
  have across := transit_meet sym ee whole tag fi off ee ee tp sq
    ((reread_agree sym (table_orbit back) e e t s ee).mpr ts)
    ((reread_agree sym (table_orbit back) e e p q ee).mpr pq)
  have side := transit_meet sym ee whole tag fi off de le tp xy dt dp
  exact transit_answer sym ee whole tag unit fi off de ke sq xy ds
    (transit_join (transit_rev across) side)

#print axioms transit_meet
#print axioms transit_answer
#print axioms transit_bit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

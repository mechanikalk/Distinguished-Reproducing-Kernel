import RHFinishCross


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



/-- Construct the final reading on the left using the original
    second coordinate. There is no need to find another one. -/
theorem finish_left (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (cross : ∀ a b, Contact.A Q e a → Contact.A Q f b →
      ∃ x, Contact.Agree Q e x a ∧ Contact.Agree Q f x b)
    (ke : Q k e) (eu : Contact.A Q e u) (read : CrossReading Q e f k a b z) :
    ∃ v, CrossReading Q e f k u b v := by
  obtain ⟨_,eb,_,t,_,ft,tb,_⟩ := read
  obtain ⟨y,yu,yt⟩ := cross u t eu ft
  obtain ⟨v,ev,yv⟩ := reach_project sym flat reg resolve ke y
  exact ⟨v,eu,eb,ev,t,y,ft,tb,yu,yt,yv⟩

/-- The right side always evaluates at a joint contact. -/
theorem finish_right (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (cross : ∀ a b, Contact.A Q e a → Contact.A Q f b →
      ∃ x, Contact.Agree Q e x a ∧ Contact.Agree Q f x b)
    (de : Q d e) (df : Q d f) (ea : Contact.A Q e a) :
    ∃ w, CrossReading Q e f d e a w := by
  obtain ⟨t,ft,at'⟩ := reach_project sym flat reg resolve df a
  obtain ⟨q,qe,qt⟩ := cross e t (.inl am_refl) ft
  obtain ⟨w,ew,qw⟩ := reach_project sym flat reg resolve de q
  exact ⟨w,.inl am_refl,ea,ew,t,q,ft,fun i di => (at' i di).symm,qe,qt,qw⟩

/-- Direct construction of the displacement at every joint contact.
    Neither evaluation order nor a selected solution is used here. -/
theorem finish_anchor (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (cross : ∀ a b, Contact.A Q e a → Contact.A Q f b →
      ∃ x, Contact.Agree Q e x a ∧ Contact.Agree Q f x b)
    (ee : Q e e) (de : Q d e) (df : Q d f) (x : X) :
    ∃ y, LocalAnchor Q e f d x y := by
  obtain ⟨a,ea,xa⟩ := reach_project sym flat reg resolve ee x
  obtain ⟨b,fb,xb⟩ := reach_self sym flat reg resolve target (sym _ _ df) x
  obtain ⟨u,_,_,eu,t,c,ft,ta,ce,ct,cu⟩ := finish_right sym flat reg resolve cross de df ea
  obtain ⟨y,yu,yb⟩ := cross u b eu fb
  exact ⟨y,fun i fi => (xb i fi).trans (yb i fi).symm,a,t,c,u,ea,xa,ft,
    fun i di => (ta i di).symm,(ce e (.inl am_refl)).mpr ee,fun i fi => (ct i fi).symm,
    eu,fun i di => (cu i di).symm,yu⟩

/-- Completed agreement now implies equality of the two sets
    of possible answers, including all names of every answer. -/
theorem finish_complete (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (cross : ∀ a b, Contact.A Q e a → Contact.A Q f b →
      ∃ x, Contact.Agree Q e x a ∧ Contact.Agree Q f x b)
    (de : Q d e) (df : Q d f)
    (rule : ∀ k a b z u v w, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v →
      CrossReading Q e f d e z w → Contact.Row Q v w) :
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  intro k a b z u v ke az au
  obtain ⟨i,hi⟩ := finish_left sym flat reg resolve cross ke au.2.2.1 az
  obtain ⟨j,hj⟩ := finish_right sym flat reg resolve cross de df az.2.2.1
  exact ⟨fun hv => corner_name hj am_refl am_refl (am_rev (rule k a b z u v j ke az au hv hj)),
    fun hv => corner_name hi am_refl am_refl (rule k a b z u i v ke az au hi hv)⟩

#print axioms finish_left
#print axioms finish_right
#print axioms finish_anchor
#print axioms finish_complete
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

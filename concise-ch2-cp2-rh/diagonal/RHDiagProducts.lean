import RHDiagCorner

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

/-- Reading a path with the reference sent to a and then testing b
    gives the same row as exchanging a and b. This point comparison
    is equivalent to the full order law for paired changes. -/
theorem diag_products (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e) : hs_pair_order Q ↔
    ∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have axis := normalize_axis sym norm ee
  constructor
  · intro comm a b u v ea eb bu av
    obtain ⟨_,g⟩ := incidence_extend sym ee axis ea
    obtain ⟨_,h⟩ := incidence_extend sym ee axis eb
    exact comm (repeat_paired.mp (incidence_return.mp h)) (repeat_paired.mp (incidence_return.mp g))
      eb bu ea av
  intro cycle H G A B x i j l m pair other xi ij xl lm
  obtain ⟨a,ea⟩ := pair.1.1 e
  obtain ⟨b,eb⟩ := other.1.1 e
  obtain ⟨u,au⟩ := other.1.1 a
  obtain ⟨v,bv⟩ := pair.1.1 b
  have cover := echo_cover sym norm ee
  have vu := cycle a b v u (incidence_lift (repeat_paired.mpr pair) ea ea (cover e))
    (incidence_lift (repeat_paired.mpr other) eb eb (cover e))
    (incidence_lift (repeat_paired.mpr pair) ea bv (cover b))
    (incidence_lift (repeat_paired.mpr other) eb au (cover a))
  obtain ⟨t,et⟩ := (sc_join pair other).2.1.1 e
  have ut := ((sc_join pair other).2.2 ⟨a,ea,au⟩ et).mp ee
  exact diag_pin sym norm (sc_join pair other) (sc_join other pair)
    ⟨a,ea,au⟩ ⟨b,eb,bv⟩ ut ((vu t).mpr ut) ⟨i,xi,ij⟩ ⟨l,xl,lm⟩

#print axioms diag_products
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

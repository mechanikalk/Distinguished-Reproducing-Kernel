import RHExactCell
import RHDiagProducts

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


/-- A single column suffices. Only the entries in the direction
    of a known contact are compared, and only positive tests are
    used. There is no unit, slide, or second mark. -/
theorem exact_column (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (pair : sc_pair Q H G) (other : sc_pair Q A B)
    (kt : Q k t)
    (keep : ∀ x u, Contact.A Q k x → H x u → Contact.Match Q x t u s)
    (xi : H x i) (ij : A i j) (xl : A x l) (lm : H l m) :
    Contact.Row Q j m := by
  obtain ⟨y,yk⟩ := other.1.2.1 k
  obtain ⟨u,yu⟩ := pair.1.1 y
  obtain ⟨w,uw⟩ := other.1.1 u
  obtain ⟨v,kv⟩ := pair.1.1 k
  have ky := frame_direction.mpr ((other.1.2.2 yk k).mpr am_unit)
  have ws := (keep y u ky yu A B (repeat_paired.mpr other) k w yk uw).mp kt
  have vs := (keep k v (.inl am_refl) kv Eq Eq (repeat_paired.mpr (sc_refl Q)) k v rfl rfl).mp kt
  exact diag_pin sym p (sc_join pair other) (sc_join other pair)
    ⟨u,yu,uw⟩ ⟨k,yk,kv⟩ ws vs ⟨i,xi,ij⟩ ⟨l,xl,lm⟩

/-- Convert the point tests to the column needed above. -/
theorem exact_commute (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (aj : Q a j) (change : ExactChange Q a v) (other : sc_pair Q A B)
    (xi : ContactPath Q a v x i) (iu : A i u) (xl : A x l) (lm : ContactPath Q a v l m) :
    Contact.Row Q u m := by
  obtain ⟨s,_,read⟩ := change.2 j
  have pair := echo_pair sym p aj (exact_shared change)
  refine exact_column sym p (repeat_paired.mp pair) other aj (s:=s) ?_ xi iu xl lm
  intro b c _ bc H G test h g bh cg
  obtain ⟨z,az⟩ := test.1.1 a
  have id := exact_identity change
  exact read b c bc z h g (incidence_lift test az az (id a))
    (incidence_lift test az bh (id b)) (incidence_lift test az cg (id c))

/-- Every live first input of the direction reaches the representative
    in two steps of the very same exact comparison. -/
theorem exact_twice (sym : ∀ x y, Q x y → Q y x)
    (h : ReturnedCell Q k x v) (vs : Q v s) (ky : Contact.A Q k y) (yt : Q y t) :
    ∃ a j, Q a j ∧ ExactChange Q a v ∧ ContactPath Q a v y a ∧ ContactPath Q a v a v := by
  obtain ⟨a,av,ya,change⟩ := (h.2.2.resolve_left (fun z => z s vs)) y t ky yt
  have step := normalize_second sym (exact_shared change) ya av yt
  rcases ya.2 with ⟨z,_⟩|⟨_,_,⟨_,j,_,aj,_⟩,_⟩
  · exact (z t yt).elim
  exact ⟨a,j,aj,change,ya,step⟩

#print axioms exact_column
#print axioms exact_commute
#print axioms exact_twice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

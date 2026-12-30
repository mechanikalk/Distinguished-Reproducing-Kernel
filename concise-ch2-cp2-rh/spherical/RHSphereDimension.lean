import RHSphereInterlace

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- Test either graph separately. The opposite comparison in the
    paired degree theorem is supplied by the proved terminal degree. -/
theorem sphere_dimension (w : rw_marked Q e o f M D P)
    (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lval : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e b) (three : IntrinsicSum Q b e c)
    (successor : IntrinsicSum Q n e i) :
    ((∀ x y z, rgc_eval Q e o i x y z ↔ K x y z) ↔ SameRow Q n b) ∧
    ((∀ x y z, rgc_partner Q e o i x y z ↔ L x y z) ↔ SameRow Q n b) := by
  have g := an_group w
  have degree : rd_terminal Q e o i ↔ SameRow Q n b :=
    (rd_terminal_iff w two three).trans
      ⟨g.cancel (an_swap w successor) (an_swap w three),
       fun nb => g.single ((ag_rows w nb am_refl am_refl).mp successor) three⟩
  have term : rd_terminal Q e o c := (rd_terminal_iff w two three).mpr am_refl
  have paired (i j : X) := (rax_formula (K := rgc_eval Q e o i) (L := rgc_partner Q e o j) w).symm.trans
    (rax_degree w)
  have base := (paired c c).mpr ⟨term,term⟩
  constructor
  · constructor
    · intro entry
      exact degree.mp ((paired i c).mp ⟨fun x y z => (entry x y z).trans (kval x y z),base.2⟩).1
    intro nb x y z
    exact (((paired i c).mpr ⟨degree.mpr nb,term⟩).1 x y z).trans (kval x y z).symm
  constructor
  · intro entry
    exact degree.mp ((paired c i).mp ⟨base.1,fun x y z => (entry x y z).trans (lval x y z)⟩).2
  intro nb x y z
  exact (((paired c i).mpr ⟨term,degree.mpr nb⟩).2 x y z).trans (lval x y z).symm

#print axioms sphere_dimension
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

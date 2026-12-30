import FplCubicAction
import FplCubicRead

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q R H M D P : X → X → Prop} {e o f : X}
variable {K L K' L' S : X → X → X → Prop}

/-- A name for the unchanged three clauses. Used to state the conclusion for R. -/
def cr_datum (Q : X → X → Prop) : Prop :=
  (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))

/-- A correspondence fixing the mark and preserving and reflecting the graph.
    Multiple names for the same row are permitted. -/
def cr_symmetry (S : X → X → X → Prop) (e : X) (H : X → X → Prop) : Prop :=
  (∀ x, ∃ u, H x u) ∧ (∀ u, ∃ x, H x u) ∧ H e e ∧ ir_carry H S S

def cr_agree (Q R : X → X → Prop) (e : X) : Prop :=
  (∀ x y z, cr_add Q x y z ↔ cr_add R x y z) ∧
  (∀ a x y, cr_mul Q e a x y ↔ cr_mul R e a x y) ∧
  (∀ z b a, cr_graph Q e z b a ↔ cr_graph R e z b a)

/-- Contact transport carries the cubic when all three names move. -/
theorem cr_carry (sol : rax_solution Q e K L) (ee : Q e e)
    (sol' : rax_solution R e K' L') (ee' : R e e) (d : Bridge Q R H) (de : H e e) :
    ir_carry H (cr_graph Q e) (cr_graph R e) := by
  obtain ⟨p,j,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨_,dp⟩ := d.left p
  obtain ⟨_,dj⟩ := d.left j
  have w' := rw_across d de dp dj w
  intro z b a u v t dz db da
  apply (cr_read_action sol ee w z b a).trans
  apply Iff.trans _ (cr_read_action sol' ee' w' u v t).symm
  constructor
  · rintro ⟨r,h,m⟩
    obtain ⟨_,dr⟩ := d.left r
    exact ⟨_,(un_cube d de dp dz dr).mp h,(un_mul d de dp dr db da).mp m⟩
  rintro ⟨r,h,m⟩
  obtain ⟨_,dr⟩ := d.right r
  exact ⟨_,(un_cube d de dp dz dr).mpr h,(un_mul d de dp dr db da).mpr m⟩

/-- Compare the same names on both sides. There is no change of parameter. -/
theorem cr_agree_of (add : ∀ x y z, cr_add Q x y z ↔ cr_add R x y z)
    (mul : ∀ a x y, cr_mul Q e a x y ↔ cr_mul R e a x y) : cr_agree Q R e := by
  refine ⟨add,mul,?_⟩
  intro z b a
  constructor
  · rintro ⟨c,d,r,s,p,q,m⟩
    exact ⟨c,d,r,(add e z c).mp s,(mul c c d).mp p,(mul c d r).mp q,(mul r b a).mp m⟩
  rintro ⟨c,d,r,s,p,q,m⟩
  exact ⟨c,d,r,(add e z c).mpr s,(mul c c d).mpr p,(mul c d r).mpr q,(mul r b a).mpr m⟩

/-- An off-axis row, two valid contacts, identical arithmetic and a symmetry
    of the common graph identifying the two presentations. -/
def cr_ambiguity (Q : X → X → Prop) (e : X) : Prop :=
  ∃ R H f, cr_datum R ∧ R e e ∧ cr_agree Q R e ∧
    cr_symmetry (cr_graph Q e) e H ∧ Bridge R Q H ∧
    ¬ cr_axis (cr_graph Q e) f ∧ ¬ Q f e ∧ R f e

theorem cr_compare (sol : rax_solution Q e K L) (ee : Q e e) : cr_ambiguity Q e := by
  obtain ⟨o,f,M,D,P,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have d := cr_bridge w
  have de := cr_fixed w am_unit
  have dz := cr_fixed w (am_null w)
  obtain ⟨j,hj⟩ := d.right f
  have w' := rw_across d.flip de dz hj w
  have ee' := (d.edge de de).mpr ee
  have sol' : rax_solution (cr_pull Q e o f) e
      (ac_compact (cr_pull Q e o f) e o) (ac_partner (cr_pull Q e o f) e o) :=
    rax_solution_iff.mpr (au_criterion.mpr ⟨o,j,_,_,_,w',fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩)
  have agree : cr_agree Q (cr_pull Q e o f) e :=
    cr_agree_of
      (fun x y z => (cr_add_iff sol ee x y z).trans
        ((cr_sum_pull w x y z).trans (cr_add_iff sol' ee' x y z).symm))
      (fun a x y => (cr_mul_iff sol ee w a x y).trans
        ((cr_mul_pull w a x y).trans (cr_mul_iff sol' ee' w' a x y).symm))
  refine ⟨_,_,f,polar_recover sol' ee',ee',agree,⟨d.left,d.right,de,?_⟩,d,?_,cr_diff w ee⟩
  · intro z b a u v t dz' db da
    exact (agree.2.2 z b a).trans (cr_carry sol' ee' sol ee d de dz' db da)
  intro axis
  have fx := cr_fixed w (frame_direction.mp ((cr_read_axis sol ee f).mp axis))
  exact (cr_diff w ee).1 ((d.edge fx de).mp (cr_diff w ee).2)

#print axioms cr_datum
#print axioms cr_symmetry
#print axioms cr_agree
#print axioms cr_carry
#print axioms cr_agree_of
#print axioms cr_ambiguity
#print axioms cr_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

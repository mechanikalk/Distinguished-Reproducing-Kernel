import RHEarlyIndependent

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- A comparison on any paired preimage of the first direction
    tests every live point along that direction. -/
theorem early_basis_first (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (xe : Q x e) (p : sc_pair Q H G) (cx : H c x)
    (read : Contact.Match Q c u c v) : Same Q x u v := by
  intro t xt
  have test (nt : ¬ Origin Q t) : Q t u ↔ Q t v := by
    obtain ⟨_,_,q,h⟩ := early_line_motion sym loop zero rot fe run cover xe (rw_align xt) nt
    exact read _ _ (repeat_paired.mpr (sc_join p q)) t t ⟨x,cx,h⟩ ⟨x,cx,h⟩
  exact ⟨fun a => sym _ _ ((test (fun z => z u (sym _ _ a))).mp (sym _ _ a)),
    fun b => sym _ _ ((test (fun z => z v (sym _ _ b))).mpr (sym _ _ b))⟩

/-- Pull a test along the perpendicular direction back to the
    first direction, then transport the paired action itself. -/
theorem early_basis_second (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (xe : Q x e) (p : sc_pair Q H G) (cx : H c x) (cd : R c d) (xy : R x y)
    (read : Contact.Match Q d u d v) : Same Q y u v := by
  intro t yt
  obtain ⟨i,it⟩ := rot.1.right t
  have line := (ir_aligned rot.1 xy it).mpr (rw_align yt)
  have test (nt : ¬ Origin Q t) : Q t u ↔ Q t v := by
    obtain ⟨_,_,q,h⟩ := early_line_motion sym loop zero rot fe run cover xe line
      (fun z => nt ((rot.1.origin it).mp z))
    have r := ir_pair rot.1 (sc_join p q)
    exact read _ _ (repeat_paired.mpr r) t t ⟨c,i,cd,it,x,cx,h⟩ ⟨c,i,cd,it,x,cx,h⟩
  exact ⟨fun a => sym _ _ ((test (fun z => z u (sym _ _ a))).mp (sym _ _ a)),
    fun b => sym _ _ ((test (fun z => z v (sym _ _ b))).mpr (sym _ _ b))⟩

/-- The two comparisons on a rescaled point and its perpendicular
    already determine every row. -/
theorem early_basis_separate (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (diag : ∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False)
    (xe : Q x e) (p : sc_pair Q H G) (cx : H c x) (cd : R c d) :
    ∀ {u v}, Contact.Match Q c u c v → Contact.Match Q d u d v → SameRow Q u v := by
  intro u v first second
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨y,xy⟩ := rot.1.left x
  have sep : Generation.Separates Q x y := (early_perp_coordinates sym loop zero rot fe whole cover both slide oe
    xe xy (fun h => diag x o xe h zero)).2
  exact sep (early_basis_first sym loop zero rot fe run cover xe p cx first)
    (early_basis_second sym loop zero rot fe run cover xe p cx cd xy second)

#print axioms early_basis_first
#print axioms early_basis_second
#print axioms early_basis_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

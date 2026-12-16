import ReturnEntryDatum

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

variable {x' y' t' u' v' : Y} {N' : Y → Y → Prop}

/-- Pull one exact probe back through an incidence bridge. Its result
does not depend on which representative of the moved row was used. -/
theorem ent_pull_probe {A B : Y → Y → Prop} (d : Bridge Q R F)
    (dx : F x x') (dy : F y y') (p : sc_pair R A B) :
    Chain (ir_push (Reverse F) A) Q x y ↔ Chain A R x' y' := by
  obtain ⟨z',xz⟩ := p.1.1 x'
  obtain ⟨z,dz⟩ := d.right z'
  have step : ir_push (Reverse F) A x z := ⟨x',z',dx,dz,xz⟩
  exact (ent_row (ir_pair d.flip p) step).trans
    ((d.edge dz dy).trans (ent_row p xz).symm)

/-- Transport of an entry needs exact probes only at the destination. -/
theorem ent_push_same (d : Bridge Q R F)
    (dx : F x x') (dy : F y y') (du : F u u') (dv : F v v')
    (upgrade : ∀ A B, pmv_pair R A B → sc_pair R A B)
    (s : ent_same Q x y u v) : ent_same R x' y' u' v' := by
  intro A B p
  have m := upgrade _ _ p
  exact (ent_pull_probe d dx dy m).symm.trans
    ((s _ _ (pmv_of (ir_pair d.flip m))).trans (ent_pull_probe d du dv m))

/-- A chosen radial label need only remain aligned in the new table.
The target base removes the possible ambiguity at its reference row. -/
theorem ent_push_into (h' : cpx_base R E O N') (d : Bridge Q R F)
    (de : F e E) (dx : F x x') (dy : F y y') (dt : F t t')
    (k : ent_kernel Q e x y t) : ent_kernel R E x' y' t' := by
  obtain ⟨_,ne,ax,_⟩ := ent_facts h'
  have al : Aligned Q e t := ⟨t,k.1,fun _ => Iff.rfl⟩
  exact ⟨co_radial ax ne ((ir_aligned d de dt).mp al),
    ent_push_same d dx dy de dt (cpx_pairs h').1 k.2⟩

/-- Entry values are carried by the same bridge as their arguments.
Neither table needs to have separated rows. No product trial is used. -/
theorem ent_push_kernel (h : cpx_base Q e o M) (h' : cpx_base R E O N')
    (d : Bridge Q R F) (de : F e E) (dx : F x x') (dy : F y y') (dt : F t t') :
    ent_kernel Q e x y t ↔ ent_kernel R E x' y' t' :=
  ⟨ent_push_into h' d de dx dy dt,ent_push_into h d.flip de dx dy dt⟩

/-- Even at an unmarked destination the old value remains readable
up to alignment whenever the destination probes reflect incidence. -/
theorem ent_push_aligned (d : Bridge Q R F) (de : F e E) (dx : F x x')
    (dy : F y y') (dt : F t t')
    (upgrade : ∀ A B, pmv_pair R A B → sc_pair R A B)
    (k : ent_kernel Q e x y t) : Aligned R E t' ∧ ent_same R x' y' E t' :=
  ⟨(ir_aligned d de dt).mp ⟨t,k.1,fun _ => Iff.rfl⟩,ent_push_same d dx dy de dt upgrade k.2⟩

/-- With only the source marked, the destination can still read an
actual radial representative when probes reflect and its incidence
is symmetric. The selected value then agrees up to duplicate rows. -/
theorem ent_push_representative (d : Bridge Q R F) (de : F e E)
    (dx : F x x') (dy : F y y') (dt : F t t')
    (upgrade : ∀ A B, pmv_pair R A B → sc_pair R A B)
    (sym : ∀ a b, R a b → R b a)
    (k : ent_kernel Q e x y t) :
    ∃ w, SameRow R w t' ∧ ent_kernel R E x' y' w := by
  obtain ⟨⟨w,rw,wt⟩,s⟩ := ent_push_aligned d de dx dy dt upgrade k
  refine ⟨w,wt,rw,?_⟩
  intro A B p
  apply (s _ _ p).trans
  exact ⟨fun ⟨i,ei,it⟩ => ⟨i,ei,sym _ _ ((wt i).mpr (sym _ _ it))⟩,
    fun ⟨i,ei,iw⟩ => ⟨i,ei,sym _ _ ((wt i).mp (sym _ _ iw))⟩⟩

#print axioms ent_pull_probe
#print axioms ent_push_same
#print axioms ent_push_into
#print axioms ent_push_kernel
#print axioms ent_push_aligned
#print axioms ent_push_representative
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

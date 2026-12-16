import RowsField
import RowsGraphAxis

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.RowField
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open NativeIncidenceDiagram.PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open ClaudeModel ClaudeModel.Fld Rows RowsSpan
local notation "Ax" => {q : X // Radial Q e q}

open RowsGraph

/-- Form an ordinary Lean field on the original radial subtype.
    D supplies only the geometric height operation. There is no
    arithmetic or law on D in the input. -/
theorem rows_assemble (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (D : X → X → Ax → Ax → Ax)
    (cut : ∀ x y t b, Intercept Q e f o x y t.val b.val (D x y t b).val) :
    ∃ F : Fld Ax, F.zero.val=o ∧ F.one.val=e ∧
      (∀ a b, Plus Q e f a.val b.val (F.add a b).val) ∧
      (∀ a b, Times Q e f a.val b.val (F.mul a b).val) ∧
      (∀ a, Adjoint Q e f a.val (F.conj a).val) ∧ F.inv F.zero=F.zero := by
  let Z : Ax := ⟨o,zero_axis p.origin⟩
  let E : Ax := ⟨e,.inl rfl⟩
  let cj := fun a : Ax => D e a.val Z E
  let neg := fun a : Ax => D o e a E
  let add := fun a b : Ax => D a.val e (neg b) E
  let mul := fun a b : Ax => D a.val (cj b).val Z E
  let inv := fun a : Ax => D e e Z (cj a)
  have sj (a : Ax) : Adjoint Q e f a.val (cj a).val :=
    (rows_cut_star p a.property).mp (cut e a.val Z E)
  have sn (a : Ax) : Plus Q e f a.val (neg a).val o :=
    (rows_cut_sub p (zero_axis p.origin)).mp (cut o e a E)
  have sa (a b : Ax) : Plus Q e f a.val b.val (add a b).val :=
    (rows_cut_add p a.property (sn b)).mp (cut a.val e (neg b) E)
  have sm (a b : Ax) : Times Q e f a.val b.val (mul a b).val :=
    (rows_cut_times p a.property (sj b)).mp (cut a.val (cj b).val Z E)
  have si (a : Ax) (na : a.val≠o) : Times Q e f (inv a).val a.val e :=
    (rows_cut_inv p (sj a) na).mp (cut e e Z (cj a))
  obtain ⟨F,hz,he,ha,hm,_,hi,hj⟩ := rows_field_laws p anc ab add mul neg inv cj sa sm sn si sj
  refine ⟨F,hz,he,ha.symm ▸ sa,hm.symm ▸ sm,hj.symm ▸ sj,?_⟩
  have jz : (cj F.zero).val=o := adjoint_unique p (sj F.zero) (by rw [hz]; exact adjoint_zero p)
  have eq : (inv F.zero).val=o := rows_cut_unique p (cut e e Z (cj F.zero)) (.inl ⟨jz,rfl⟩)
  rw [hi]
  exact Subtype.ext (eq.trans hz.symm)

/-- Any aligned field on these same axial points realizes the
    scalar graph by the ordinary subtype projection. -/
theorem rows_field_graph (p : Spine Q e f o) (F : Fld Ax)
    (sa : ∀ a b, Plus Q e f a.val b.val (F.add a b).val)
    (sm : ∀ a b, Times Q e f a.val b.val (F.mul a b).val)
    (sj : ∀ a, Adjoint Q e f a.val (F.conj a).val) :
    @rows_graph_axis Ax X F Q e f (fun x u => u.val=x) := by
  refine ⟨fun x => ⟨fun rx => ⟨⟨x,rx⟩,rfl⟩,?_⟩,fun a => ⟨a.val,rfl⟩,?_,?_,?_⟩
  · rintro ⟨a,rfl⟩
    exact a.property
  · rintro _ _ _ a b c s rfl rfl rfl
    exact Subtype.ext (p.incidence.single p.moves s (sa a b))
  · rintro _ _ _ a b c s rfl rfl rfl
    exact Subtype.ext (p.incidence.rays.single s (sm a b))
  rintro _ _ a b s rfl rfl
  exact Subtype.ext (adjoint_unique p s (sj a))

#print axioms rows_assemble
#print axioms rows_field_graph
end Concise.FieldModel.RowField

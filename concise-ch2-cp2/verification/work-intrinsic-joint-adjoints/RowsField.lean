import RowsRead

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

/-- An operation on axial points only has to return the result of its
    incidence test. Every field law, including the norm conditions,
    is a consequence of the table. -/
theorem rows_field_laws (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (add mul : Ax → Ax → Ax) (neg inv conj : Ax → Ax)
    (sa : ∀ a b, Plus Q e f a.val b.val (add a b).val)
    (sm : ∀ a b, Times Q e f a.val b.val (mul a b).val)
    (sn : ∀ a, Plus Q e f a.val (neg a).val o)
    (si : ∀ a, a.val≠o → Times Q e f (inv a).val a.val e)
    (sj : ∀ a, Adjoint Q e f a.val (conj a).val) :
    ∃ F : Fld Ax, F.zero.val=o ∧ F.one.val=e ∧
      F.add=add ∧ F.mul=mul ∧ F.neg=neg ∧ F.inv=inv ∧ F.conj=conj := by
  let Z : Ax := ⟨o,zero_axis p.origin⟩
  let E : Ax := ⟨e,.inl rfl⟩
  have ext {x y : Ax} (eq : x.val=y.val) : x=y := by
    cases x
    cases y
    cases eq
    rfl
  have op := Seed.moves p.incidence p.moves
  have uniq {a b : X} {c d : Ax} (m : Times Q e f a b c.val)
      (n : Times Q e f a b d.val) : c=d := ext (p.incidence.rays.single m n)
  refine ⟨⟨Z,E,add,mul,neg,inv,conj,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact fun a b c => ext (p.plus_assoc (sa a b) (sa b c) (sa _ _) (sa _ _))
  · exact fun a b => ext (op.single p.origin (sa a b) (op.commute p.origin (sa b a)))
  · exact fun a => ext (op.single p.origin (sa a Z) (op.plus_zero a.property p.origin))
  · exact fun a => ext (op.single p.origin (sa a (neg a)) (sn a))
  · exact fun a b c => ext (p.mul_assoc (sm a b) (sm b c) (sm _ _) (sm _ _))
  · exact fun a b => uniq (sm a b) (ab (sm b a))
  · exact fun a => uniq (sm a E) (p.unit_right a.property)
  · exact fun a b c => ext (op.single p.origin
      (p.left_dist (sa b c) (sm a b) (sm a c) (sm a (add b c))) (sa _ _))
  · exact fun a ne => uniq (sm a (inv a)) (ab (si a (fun eq => ne (ext eq))))
  · exact fun a b => ext (adjoint_unique p (sj (add a b))
      ((sj a).add p (sj b) (sa a b) (sa _ _)))
  · exact fun a b => ext (adjoint_unique p (sj (mul a b))
      ((sj a).product p (sj b) (sm a b) (ab (sm _ _))))
  · exact fun a => ext (adjoint_unique p (sj (conj a)) ((sj a).reverse p))
  · exact fun eq => p.arithmetic.distinct (congrArg Subtype.val eq)
  · intro a b
    exact (axis_split p a.property b.property).imp ext (fun ne eq => ne (congrArg Subtype.val eq))
  · intro a b eq
    have hz : Origin Q (add (mul a (conj a)) (mul b (conj b))).val := eq.symm ▸
      (show Origin Q Z.val from p.origin)
    obtain ⟨a0,b0⟩ := anisotropic p (sj a) (sj b) (sm a _) (sm b _) (sa _ _) hz
    exact ⟨ext (p.pin a0),ext (p.pin b0)⟩
  · intro a b
    obtain ⟨t,u,j,m⟩ := square_sum p anc ⟨_,_,sj a,sm a _⟩ ⟨_,_,sj b,sm b _⟩ (sa _ _)
    let w : Ax := ⟨t,j.radial⟩
    have ut : u=(conj w).val := adjoint_unique p j (sj w)
    exact ⟨w,uniq (sm w (conj w)) (ut ▸ m)⟩

#print axioms rows_field_laws
end Concise.FieldModel.RowField

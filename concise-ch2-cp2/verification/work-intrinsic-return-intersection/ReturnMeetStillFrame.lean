import ReturnCoTower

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


/-- In a stationary reference frame the displacement exchanges the two
marks. We test the possibility that the exception has a contact.
There are exactly three possible comparisons on this direction. -/
theorem mt_st_frame (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (contactO : ∃ t, Q o t) (turns : co_turns Q e o)
    (miss : ¬ ∃ z, Q e z ∧ Q o z) (fixed : rb_still Q e) :
    (∀ x, Radial Q e x → x=e ∨ x=o) ∧
    (∀ x, ∃ D y, Bridge Q Q D ∧ D x y ∧ (y=e ∨ y=o)) ∧
    Q e e ∧ ¬ Q o e ∧ ¬ Q o o ∧ M e o ∧ (∃ t, Q o t) ∧
    (∀ x, Q x e ∨ Q x o ∨ sx_quiet Q e x) ∧
    (∀ x y, M x y → (Q x e ↔ sx_quiet Q e y)) ∧
    (∃ f k, sx_quiet Q f e ∧ Q e k ∧ ∀ x, sx_quiet Q f x → Q x k → x=e) := by
  obtain ⟨turn,f,_,q,_,_,test⟩ := turns
  have ne := ex_live_e sym step
  have neq : e≠o := fun eq => free (eq ▸ step.2.1)
  have axis (x : X) (r : Radial Q e x) : x=e ∨ x=o := by
    rcases co_axis test _ r with eq|⟨⟨_,_,p,ex⟩,_⟩
    · exact .inr eq
    have same := fixed _ _ p _ ex
    exact .inl (r.resolve_right fun h => ne fun t et => h ⟨t,et,(same _).mp et⟩).symm
  have spin : ∀ x, ∃ D y, Bridge Q Q D ∧ D x y ∧ (y=e ∨ y=o) := by
    intro x
    obtain ⟨y,D,d,xy,z,r,row⟩ := turn x
    obtain ⟨T,g,l⟩ := ex_bridge sym d
    exact ⟨T,z,g,l x y z xy (fun i => (row i).symm),axis _ r⟩
  have contact := (ex_contact_of sym step q).2
  have no : ¬ Q o e := fun oe => (contact o e step.2.1).mp oe o (.inr miss) (sym _ _ oe)
  obtain ⟨t,r,et⟩ := (step.2.2 _ _ step.2.1).resolve_left no
  have te := (axis _ r).resolve_right fun h => no (h ▸ sym _ _ et)
  have ee : Q e e := te ▸ et
  obtain ⟨y,ey⟩ := step.1.total e
  have ry : Radial Q e y := by
    right
    rintro ⟨k,ek,yk⟩
    have same := (step.1.compare (fun h => h e (sym _ _ ek)) step.2.1 ey).mpr (rb_shift_meet sym ek yk)
    exact miss ⟨k,ek,(same k (.inl rfl)).mpr ek⟩
  have yo := (axis _ ry).resolve_left fun eq => free (eq ▸ ey)
  subst y
  have oo := (contact e o ey).mp ee o (.inr miss)
  refine ⟨axis,spin,ee,no,oo,ey,?_,?_,contact,?_⟩
  · exact contactO
  · intro x
    obtain ⟨u,ux⟩ := step.1.onto x
    rcases step.2.2 _ _ ux with ue|⟨w,rw,xw⟩
    · exact .inr (.inr ((contact _ _ ux).mp ue))
    exact (axis w rw).elim (fun s => .inl (s ▸ xw)) (fun s => .inr (.inl (s ▸ xw)))
  obtain ⟨S,k,l,se,ek,pin⟩ := co_ref test neq
  obtain ⟨b,_,be,all⟩ := er_last l ne se
  exact ⟨b,k,be,ek,fun x h => pin x (all x h)⟩

#print axioms mt_st_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

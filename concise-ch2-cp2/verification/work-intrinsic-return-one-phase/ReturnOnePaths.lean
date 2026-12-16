import ReturnBareRecovery

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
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
variable {L : X → X → X → Prop}
/-- Equality at the reference determines both components on rows.
    Here the second component is read in reverse. -/
theorem op_mate (base : cpx_base Q e o M)
    (p : sc_pair Q A B) (q : sc_pair Q H J) (ea : A e a) (ha : H e a)
    (bx : B b x) (cx : J c x) : SameRow Q b c := by
  intro t
  obtain ⟨u,tu⟩ := p.1.1 t
  obtain ⟨v,tv⟩ := q.1.1 t
  have same := ls_faithful base p q ea ha (fun _ => Iff.rfl) tu tv
  exact (sc_swap base.1 p).2.2 bx tu |>.trans
    ((show Q x u ↔ Q x v from
      ⟨fun k => base.1 _ _ ((same _).mp (base.1 _ _ k)),
       fun k => base.1 _ _ ((same _).mpr (base.1 _ _ k))⟩).trans
      ((sc_swap base.1 q).2.2 cx tv).symm)

/-- The two orders of A and P ∘ B⁻¹ meet at a single name,
    starting at e with the prescribed image a under A. -/
def op_path (P A B : X → X → Prop) (e a : X) :=
  ∃ b c d z, B b e ∧ P b c ∧ A c z ∧ B d a ∧ P d z

theorem op_replace (base : cpx_base Q e o M)
    (r : sc_pair Q P T) (p : sc_pair Q A B) (q : sc_pair Q H J)
    (ea : A e a) (ha : H e a) (path : op_path P A B e a) :
    op_path P H J e a := by
  obtain ⟨b,c,d,z,be,bc,cz,da,dz⟩ := path
  obtain ⟨b',be'⟩ := q.2.1.2.1 e
  obtain ⟨d',da'⟩ := q.2.1.2.1 a
  have back := rb_shift_back (sc_swap base.1 p)
  have rb := (ls_image base back (b:=b) be).1
  have rd := (ls_image base (sc_join p back) (b:=d) ⟨a,ea,da⟩).1
  obtain rfl := ent_row_pin base rb (op_mate base p q ea ha be be')
  obtain rfl := ent_row_pin base rd (op_mate base p q ea ha da da')
  obtain ⟨z',cz'⟩ := q.1.1 c
  have rz := (ls_image base (sc_join (sc_join back r) p) (b:=z) ⟨c,⟨_,be,bc⟩,cz⟩).1
  obtain rfl := ent_row_pin base rz (ls_faithful base p q ea ha (fun _ => Iff.rfl) cz cz')
  exact ⟨_,_,_,_,be',bc,cz',da',dz⟩

theorem op_from_read (base : cpx_base Q e o M) (r : sc_pair Q P T)
    (read : phl_read Q e P) (p : sc_pair Q A B) (ea : A e a) :
    op_path P A B e a := by
  obtain ⟨u,v,⟨c,⟨b,be,bc⟩,cu⟩,⟨a',ea',d,da,dv⟩,row⟩ := read A B p
  obtain rfl := ent_row_pin base (ls_image base p ea).1 (sc_row p ea ea')
  have back := rb_shift_back (sc_swap base.1 p)
  have ru := (ls_image base (sc_join (sc_join back r) p) (b:=u) ⟨c,⟨b,be,bc⟩,cu⟩).1
  obtain rfl := ent_row_pin base ru row
  exact ⟨_,_,_,_,be,bc,cu,da,dv⟩

#print axioms op_mate
#print axioms op_path
#print axioms op_replace
#print axioms op_from_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

import ReturnSinglePositive
import ReturnCentralCell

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
/-- Only existential representatives and a shared positive reading are tested. -/
def sgl_match (Q : X → X → Prop) (x y : X) :=
  ∀ A B, pmv_pair Q A B →
    ∃ u v w z H J, A x u ∧ A y v ∧ B w x ∧ B z y ∧
      pmv_pair Q H J ∧ Chain H Q u v ∧ Chain H Q w z

theorem sgl_reuse (sym : ∀ a b, Q a b → Q b a) (p : sc_pair Q H J)
    (r : SameRow Q x u) (s : SameRow Q y v) (hit : Chain H Q x y) :
    Chain H Q u v := by
  obtain ⟨i,xi,iy⟩ := hit
  obtain ⟨j,uj⟩ := p.1.1 u
  exact ⟨j,uj,sym _ _ ((s j).mp (sym _ _ (((ge_rows p xi uj).mp r y).mp iy)))⟩

theorem sgl_one (fr : sgl_frame Q e o M) (ne : ¬ ent_same Q x y y x) :
    Concise.ContactInput.datum Q ↔ sgl_match Q x y := by
  have old := sgl_exact.mp fr
  have b := (ent_marked.mp old).1
  apply (sgl_literal.trans (sgl_iff.trans (zcn_cell old ne))).trans
  constructor
  · intro kept A B p
    obtain ⟨u,xu⟩ := p.1.1 x
    obtain ⟨v,yv⟩ := p.1.1 y
    obtain ⟨w,wx⟩ := p.2.1.2.1 x
    obtain ⟨z,zy⟩ := p.2.1.2.1 y
    obtain ⟨H,J,q,hit⟩ := sgl_signal fr ne p xu yv
    exact ⟨u,v,w,z,H,J,xu,yv,wx,zy,q,hit,(kept A B p u v w z xu yv wx zy H J q).mp hit⟩
  intro test A B p u v w z xu yv wx zy
  obtain ⟨i,j,k,l,H,J,xi,yj,kx,ly,q,left,right⟩ := test A B p
  have m := (cpx_pairs b).1 A B p
  have n := rb_shift_back (sc_swap b.1 m)
  have useHit := (cpx_pairs b).1 H J q
  have first := sgl_reuse b.1 useHit (sc_row m xi xu) (sc_row m yj yv) left
  have second := sgl_reuse b.1 useHit
    (sc_row n (x:=x) (y:=k) (z:=w) kx wx) (sc_row n (x:=y) (y:=l) (z:=z) ly zy) right
  exact (ent_value b q first).mpr second

theorem sgl_choose (fr : sgl_frame Q e o M) :
    ∃ t, ¬ ent_same Q e t t e ∧
      (Concise.ContactInput.datum Q ↔ sgl_match Q e t) := by
  obtain ⟨t,ne⟩ := (sgl_derived fr).2.2.1
  exact ⟨t,ne,sgl_one fr ne⟩

theorem sgl_every (fr : sgl_frame Q e o M) (ne : ¬ ent_same Q x y y x)
    (test : sgl_match Q x y) (pair : pmv_pair Q A B) (au : A a u) (bv : B b v) :
    ent_same Q a b u v :=
  ent_all (sgl_iff.mp (sgl_literal.mp ((sgl_one fr ne).mpr test))) pair au bv

#print axioms sgl_match
#print axioms sgl_reuse
#print axioms sgl_one
#print axioms sgl_choose
#print axioms sgl_every
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

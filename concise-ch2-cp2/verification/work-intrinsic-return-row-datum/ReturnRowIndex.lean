import ReturnRowAcross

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
/-- A code for a row need not be the name of any point. Full agreement
    on contacts is precisely agreement of the codes. -/
def rw_indexed (Q : X → X → Prop) :=
  ∃ (Y : Type) (F : X → Y → Prop), (∀ x, ∃ a, F x a) ∧
    ∀ x y a b, F x a → F y b → (SameRow Q x y ↔ a=b)

def rw_separated (Q : X → X → Prop) :=
  ∃ (Y : Type) (R : Y → Y → Prop) (F : X → Y → Prop),
    Bridge Q R F ∧ ∀ a b, SameRow R a b → a=b

theorem rw_codes (d : Bridge Q R F) (sep : ∀ a b, SameRow R a b → a=b) :
    rw_indexed Q := by
  refine ⟨Y,F,d.left,?_⟩
  intro x y a b dx dy
  apply (ir_push_row d dx dy).trans
  exact ⟨sep _ _,fun eq => eq ▸ (show SameRow R a a from fun _ => Iff.rfl)⟩

/-- Build the comparison on occupied codes. No representative of a
    class is chosen, even for a class with many names. -/
theorem rw_construct (sym : ∀ x y, Q x y → Q y x) (idx : rw_indexed Q) : rw_separated Q := by
  obtain ⟨Y,F,cov,read⟩ := idx
  let W := {a : Y // ∃ x, F x a}
  let G (x : X) (a : W) := F x a.val
  let R (a b : W) := ∃ x y, G x a ∧ G y b ∧ Q x y
  have d : Bridge Q R G := by
    constructor
    · intro x
      obtain ⟨a,h⟩ := cov x
      exact ⟨⟨a,x,h⟩,h⟩
    · exact fun a => a.property
    intro x y a b dx dy
    refine ⟨fun p => ⟨x,y,dx,dy,p⟩,?_⟩
    rintro ⟨u,v,du,dv,uv⟩
    have first := (read u x a.val a.val du dx).mpr rfl
    have second := (read v y b.val b.val dv dy).mpr rfl
    exact sym _ _ ((second x).mp (sym _ _ ((first v).mp uv)))
  refine ⟨W,R,G,d,?_⟩
  intro a b row
  obtain ⟨x,dx⟩ := d.right a
  obtain ⟨y,dy⟩ := d.right b
  have eq : a.val=b.val := (read x y a.val b.val dx dy).mp ((ir_push_row d dx dy).mpr row)
  cases a
  cases b
  cases eq
  rfl

theorem rw_representation (sym : ∀ x y, Q x y → Q y x) :
    rw_indexed Q ↔ rw_separated Q :=
  ⟨rw_construct sym,fun ⟨_,_,_,d,h⟩ => rw_codes d h⟩

variable {Z : Type} {U' : Z → Z → Prop} {V' : Y → Z → Prop}

theorem rw_compose (d : Bridge Q R F) (g : Bridge R U' V') :
    Bridge Q U' (fun x u => ∃ y, F x y ∧ V' y u) := by
  constructor
  · intro x
    obtain ⟨y,xy⟩ := d.left x
    obtain ⟨u,yu⟩ := g.left y
    exact ⟨u,y,xy,yu⟩
  · intro u
    obtain ⟨y,yu⟩ := g.right u
    obtain ⟨x,xy⟩ := d.right y
    exact ⟨x,y,xy,yu⟩
  rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,c,h⟩
  exact (d.edge a c).trans (g.edge b h)

theorem rw_indices (d : Bridge Q R F) (h : rw_indexed R) : rw_indexed Q := by
  obtain ⟨Z,H,live,read⟩ := h
  refine ⟨Z,fun x a => ∃ u, F x u ∧ H u a,?_,?_⟩
  · intro x
    obtain ⟨u,fu⟩ := d.left x
    obtain ⟨a,ha⟩ := live u
    exact ⟨a,u,fu,ha⟩
  rintro x y a b ⟨u,fu,ha⟩ ⟨v,fv,hb⟩
  exact (ir_push_row d fu fv).trans (read u v a b ha hb)

/-- An earlier geometric frame supplies all row codes before any
    cyclic test or solution law is used. Its mark can be unrelated
    to the mark chosen for return. -/
theorem rw_index_of_frame (fr : sgl_frame Q e o M) : rw_indexed Q := by
  have old := sgl_exact.mp fr
  obtain ⟨D,N,_,s,g⟩ := ent_origin old
  obtain ⟨Y,R,G,E,I,O,d,sep,_⟩ := uc_plane g
  obtain ⟨Z,F,cov,read⟩ := rw_codes d sep
  exact ⟨Z,F,cov,fun x y a b i j =>
    (lm_twist_row fr.1 s).symm.trans (read x y a b i j)⟩

#print axioms rw_indexed
#print axioms rw_separated
#print axioms rw_codes
#print axioms rw_construct
#print axioms rw_representation
#print axioms rw_compose
#print axioms rw_indices
#print axioms rw_index_of_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

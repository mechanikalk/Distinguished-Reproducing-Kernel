import ReturnExteriorBlocks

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

open HistoricalGram

namespace Exterior
variable {s : Bool} {q r : X} {A B C F U V W : X × X × X}
variable {L M N R S T H J P : X × X}


/-- Reversing the two rows is multiplication by minus one. -/
def oriented (Q : X → X → Prop) (e f : X) (s : Bool) (L M : X × X) (u : X) :=
  if s then minor Q e f L M u else minor Q e f M L u

/-- The signed alternating product. Both non-leading coordinates change
orientation on the indefinite side. -/
def wedge (Q : X → X → Prop) (e f : X) (s : Bool) (A B U : X × X × X) :=
  minor Q e f (A.2.1,B.2.1) (A.2.2,B.2.2) U.1 ∧
  oriented Q e f s (A.2.2,B.2.2) (A.1,B.1) U.2.1 ∧
  oriented Q e f s (A.1,B.1) (A.2.1,B.2.1) U.2.2

/-- Signed cross-pole, using the conjugate of the signed minors. -/
def pole (Q : X → X → Prop) (e f : X) (s : Bool) (A B U : X × X × X) :=
  ∃ V, wedge Q e f s A B V ∧ hg_star Q e f V U

/-- The exterior Hermitian pairing is the determinant of four independently
evaluated homogeneous pairings. Its definition does not use poles. -/
def pairing (Q : X → X → Prop) (e f : X) (s : Bool) (A B C F : X × X × X) (u : X) :=
  ∃ i j k l, hg_form Q e f s A C i ∧ hg_form Q e f s A F j ∧
    hg_form Q e f s B C k ∧ hg_form Q e f s B F l ∧ minor Q e f (i,j) (k,l) u

theorem oriented_value (p : Spine Q e f o) (s : Bool) (l : row Q e L) (r : row Q e M) :
    ∃ u, Radial Q e u ∧ oriented Q e f s L M u := by
  cases s
  · exact minor_value p r l
  exact minor_value p l r

theorem oriented_single (p : Spine Q e f o) (l : oriented Q e f s L M a)
    (r : oriented Q e f s L M b) : a=b := by
  cases s
  · exact minor_single p (L:=M) (M:=L) l r
  exact minor_single p (L:=L) (M:=M) l r

theorem wedge_single (p : Spine Q e f o) (l : wedge Q e f s A B U) (r : wedge Q e f s A B V) :
    U=V := hg_eq (minor_single p l.1 r.1) (oriented_single p l.2.1 r.2.1)
      (oriented_single p l.2.2 r.2.2)

theorem wedge_value (p : Spine Q e f o) (s : Bool) (ha : hg_vector Q e A) (hb : hg_vector Q e B) :
    ∃ U, hg_vector Q e U ∧ wedge Q e f s A B U := by
  have x : row Q e (A.1,B.1) := ⟨ha.1,hb.1⟩
  have y : row Q e (A.2.1,B.2.1) := ⟨ha.2.1,hb.2.1⟩
  have z : row Q e (A.2.2,B.2.2) := ⟨ha.2.2,hb.2.2⟩
  obtain ⟨a,ra,h⟩ := minor_value p y z
  obtain ⟨b,rb,i⟩ := oriented_value p s z x
  obtain ⟨c,rc,j⟩ := oriented_value p s x y
  exact ⟨(a,b,c),⟨ra,rb,rc⟩,h,i,j⟩

theorem pole_vector (h : pole Q e f s A B U) : hg_vector Q e U := by
  obtain ⟨_,_,g⟩ := h
  exact ⟨g.1.1,g.2.1.1,g.2.2.1⟩

theorem pole_unique (p : Spine Q e f o) (l : pole Q e f s A B U) (r : pole Q e f s A B V) :
    U=V := by
  obtain ⟨_,w,h⟩ := l
  obtain ⟨_,t,g⟩ := r
  obtain rfl := wedge_single p w t
  exact hg_eq (adjoint_unique p h.1 g.1) (adjoint_unique p h.2.1 g.2.1)
    (adjoint_unique p h.2.2 g.2.2)

theorem pole_value (p : Spine Q e f o) (s : Bool) (ha : hg_vector Q e A) (hb : hg_vector Q e B) :
    ∃ U, pole Q e f s A B U ∧ ∀ V, pole Q e f s A B V → V=U := by
  obtain ⟨_,r,w⟩ := wedge_value p s ha hb
  obtain ⟨_,h,_⟩ := hg_star_exists p r
  exact ⟨_,⟨_,w,h⟩,fun _ l => pole_unique p l ⟨_,w,h⟩⟩

theorem pairing_value (p : Spine Q e f o) (s : Bool)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) (hc : hg_vector Q e C) (hf : hg_vector Q e F) :
    ∃ u, Radial Q e u ∧ pairing Q e f s A B C F u := by
  obtain ⟨i,ri,hi⟩ := hg_value p s ha hc
  obtain ⟨j,rj,hj⟩ := hg_value p s ha hf
  obtain ⟨k,rk,hk⟩ := hg_value p s hb hc
  obtain ⟨l,rl,hl⟩ := hg_value p s hb hf
  obtain ⟨_,r,m'⟩ := minor_value p (L:=(i,j)) (M:=(k,l)) ⟨ri,rj⟩ ⟨rk,rl⟩
  exact ⟨_,r,_,_,_,_,hi,hj,hk,hl,m'⟩

theorem pairing_unique (p : Spine Q e f o)
    (a : pairing Q e f s A B C F u) (b : pairing Q e f s A B C F v) : u=v := by
  obtain ⟨_,_,_,_,i,j,k,l,m'⟩ := a
  obtain ⟨_,_,_,_,i',j',k',l',n⟩ := b
  obtain rfl := hg_unique p i i'
  obtain rfl := hg_unique p j j'
  obtain rfl := hg_unique p k k'
  obtain rfl := hg_unique p l l'
  exact minor_single p m' n

theorem pairing_adj (p : Spine Q e f o) (comm : Abelian Q e f)
    (a : pairing Q e f s A B C F u) (b : pairing Q e f s C F A B v) : Adjoint Q e f u v := by
  obtain ⟨_,_,_,_,i,j,k,l,_,_,il,jk,h⟩ := a
  obtain ⟨_,_,_,_,i',j',k',l',_,_,il',jk',g⟩ := b
  exact hg_sign_adj p (s:=false) ((hg_adj p i i').product p (hg_adj p l l') il (comm il'))
    ((hg_adj p j k').product p (hg_adj p k j') jk jk') h g

#print axioms oriented
#print axioms wedge
#print axioms pole
#print axioms pairing
#print axioms oriented_value
#print axioms oriented_single
#print axioms wedge_single
#print axioms wedge_value
#print axioms pole_vector
#print axioms pole_unique
#print axioms pole_value
#print axioms pairing_value
#print axioms pairing_unique
#print axioms pairing_adj

end Exterior
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

import HistoricalGramProjection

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
variable {s : Bool} {q r : X} {A B C U V W : X × X × X}


/-- Homogeneous vectors are triples of the recovered radial labels. -/
def hg_vector (Q : X → X → Prop) (e : X) (A : X × X × X) :=
  Radial Q e A.1 ∧ Radial Q e A.2.1 ∧ Radial Q e A.2.2

def hg_plus (Q : X → X → Prop) (e f : X) (A B C : X × X × X) :=
  Plus Q e f A.1 B.1 C.1 ∧ Plus Q e f A.2.1 B.2.1 C.2.1 ∧ Plus Q e f A.2.2 B.2.2 C.2.2

def hg_scale (Q : X → X → Prop) (e f k : X) (A B : X × X × X) :=
  Times Q e f k A.1 B.1 ∧ Times Q e f k A.2.1 B.2.1 ∧ Times Q e f k A.2.2 B.2.2

def hg_slot (Q : X → X → Prop) (e f a b u : X) :=
  ∃ c, Adjoint Q e f b c ∧ Times Q e f a c u

def hg_sign (Q : X → X → Prop) (e f : X) (s : Bool) (a b u : X) :=
  if s then Plus Q e f a b u else Plus Q e f b u a

/-- The two homogeneous pairings are a₀b₀* ± (a₁b₁* + a₂b₂*). -/
def hg_form (Q : X → X → Prop) (e f : X) (s : Bool) (A B : X × X × X) (u : X) :=
  ∃ x y z w, hg_slot Q e f A.1 B.1 x ∧ hg_slot Q e f A.2.1 B.2.1 y ∧
    hg_slot Q e f A.2.2 B.2.2 z ∧ Plus Q e f y z w ∧ hg_sign Q e f s x w u

theorem hg_slot_value (p : Spine Q e f o) (ra : Radial Q e a) (rb : Radial Q e b) :
    ∃ x, Radial Q e x ∧ hg_slot Q e f a b x := by
  obtain ⟨c,bc⟩ := adjoint_exists p rb
  obtain ⟨x,ac⟩ := p.product ra bc.1
  exact ⟨x,product_axis ac,c,bc,ac⟩

theorem hg_slot_unique (p : Spine Q e f o) (l : hg_slot Q e f a b u)
    (r : hg_slot Q e f a b v) : u=v := by
  obtain ⟨_,bl,al⟩ := l
  obtain ⟨_,br,ar⟩ := r
  obtain rfl := adjoint_unique p bl br
  exact p.incidence.rays.single al ar

theorem hg_slot_adj (p : Spine Q e f o) (l : hg_slot Q e f a b u)
    (r : hg_slot Q e f b a v) : Adjoint Q e f u v := by
  obtain ⟨_,bl,al⟩ := l
  obtain ⟨_,ar,br⟩ := r
  exact ar.product p (bl.reverse p) al br

theorem hg_slot_mul (p : Spine Q e f o) (l : hg_slot Q e f a b u)
    (ka : Times Q e f k a c) (ku : Times Q e f k u v) : hg_slot Q e f c b v := by
  obtain ⟨_,bl,al⟩ := l
  exact ⟨_,bl,p.associate ka al ku⟩

theorem hg_slot_add (p : Spine Q e f o) (l : hg_slot Q e f a b u)
    (r : hg_slot Q e f c b v) (ac : Plus Q e f a c d) (uv : Plus Q e f u v w) :
    hg_slot Q e f d b w := by
  obtain ⟨_,bl,al⟩ := l
  obtain ⟨_,br,cr⟩ := r
  obtain rfl := adjoint_unique p bl br
  obtain ⟨t,m⟩ := p.product ac.1 bl.1
  have eq := (Seed.moves p.incidence p.moves).single p.origin (p.right_dist ac al cr m) uv
  exact ⟨_,bl,eq ▸ m⟩

theorem hg_sign_value (p : Spine Q e f o) (s : Bool) (ra : Radial Q e a) (rb : Radial Q e b) :
    ∃ u, Radial Q e u ∧ hg_sign Q e f s a b u := by
  have ops := Seed.moves p.incidence p.moves
  cases s
  · obtain ⟨u,h⟩ := ops.solve p.origin rb ra
    exact ⟨u,((p.incidence.projective_plus p.moves _ _ _).mpr h).2.1,h⟩
  obtain ⟨u,h⟩ := ops.sum_exists p.origin ra rb
  exact ⟨u,h.1,h⟩

theorem hg_sign_unique (p : Spine Q e f o) (l : hg_sign Q e f s a b u)
    (r : hg_sign Q e f s a b v) : u=v := by
  have ops := Seed.moves p.incidence p.moves
  cases s
  · exact ops.cancel p.origin l r
  exact ops.single p.origin l r

theorem hg_sign_adj (p : Spine Q e f o) (ac : Adjoint Q e f a c) (bd : Adjoint Q e f b d)
    (l : hg_sign Q e f s a b u) (r : hg_sign Q e f s c d v) : Adjoint Q e f u v := by
  cases s
  · change Plus Q e f b u a at l
    have ru := ((p.incidence.projective_plus p.moves _ _ _).mpr l).2.1
    have ops := Seed.moves p.incidence p.moves
    obtain ⟨z,uz⟩ := adjoint_exists p ru
    obtain ⟨t,dt⟩ := ops.sum_exists p.origin bd.1 uz.1
    obtain rfl := adjoint_unique p (bd.add p uz l dt) ac
    exact (ops.cancel p.origin dt r) ▸ uz
  exact ac.add p bd l r

theorem hg_sign_mul (p : Spine Q e f o) (l : hg_sign Q e f s a b u)
    (ka : Times Q e f k a c) (kb : Times Q e f k b d) (ku : Times Q e f k u v) :
    hg_sign Q e f s c d v := by
  cases s
  · exact p.left_dist l kb ku ka
  exact p.left_dist l ka kb ku

theorem hg_sign_add (p : Spine Q e f o) (l : hg_sign Q e f s a b u)
    (r : hg_sign Q e f s c d v) (ac : Plus Q e f a c x) (bd : Plus Q e f b d y)
    (uv : Plus Q e f u v w) : hg_sign Q e f s x y w := by
  cases s
  · exact p.plus_medial bd uv l r ac
  exact p.plus_medial ac bd l r uv

#print axioms hg_vector
#print axioms hg_plus
#print axioms hg_scale
#print axioms hg_slot
#print axioms hg_sign
#print axioms hg_form
#print axioms hg_slot_value
#print axioms hg_slot_unique
#print axioms hg_slot_adj
#print axioms hg_slot_mul
#print axioms hg_slot_add
#print axioms hg_sign_value
#print axioms hg_sign_unique
#print axioms hg_sign_adj
#print axioms hg_sign_mul
#print axioms hg_sign_add

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

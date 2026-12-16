import ReturnHomogeneousSwap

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


theorem hg_chain (p : Spine Q e f o) (ab : Times Q e f a b c) (bd : Times Q e f b d y)
    (cd : Times Q e f c d z) : Times Q e f a y z := by
  obtain ⟨_,ay⟩ := p.product (product_axes ab).1 (product_axis bd)
  exact (p.mul_assoc ab bd cd ay).symm ▸ ay

theorem hg_mul_right (p : Spine Q e f o) (ha : hg_vector Q e A)
    (ab : hg_form Q e f s A B a) (sc : hg_scale Q e f k B C)
    (kl : Adjoint Q e f k l) (al : Times Q e f a l b) : hg_form Q e f s A C b := by
  obtain ⟨hb,hc⟩ := hg_scaled_valid sc
  obtain ⟨_,_,ba⟩ := hg_value p s hb ha
  have adj := hg_adj p ba ab
  obtain ⟨_,z⟩ := p.product (product_axes sc.1).1 adj.radial
  exact hg_reflect p hc ha (hg_mul_left p ba sc z) (kl.product p adj z al)

theorem hg_add_right (p : Spine Q e f o)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) (hc : hg_vector Q e C)
    (l : hg_form Q e f s A B u) (r : hg_form Q e f s A C v)
    (bc : hg_plus Q e f B C U) (uv : Plus Q e f u v w) : hg_form Q e f s A U w := by
  have hu : hg_vector Q e U := ⟨bc.1.1,bc.2.1.1,bc.2.2.1⟩
  obtain ⟨_,rx,ba⟩ := hg_value p s hb ha
  obtain ⟨_,ry,ca⟩ := hg_value p s hc ha
  obtain ⟨_,xy⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin rx ry
  exact hg_reflect p hu ha (hg_add_left p ba ca bc xy)
    ((hg_adj p ba l).add p (hg_adj p ca r) xy uv)

theorem hg_scaled_norm (p : Spine Q e f o) (comm : Abelian Q e f)
    (aa : hg_form Q e f s A A a) (sc : hg_scale Q e f k A C)
    (kl : Adjoint Q e f k l) (klm : Times Q e f k l m) (am : Times Q e f a m b) :
    hg_form Q e f s C C b := by
  obtain ⟨_,ka⟩ := p.product (product_axes klm).1 (product_axes am).1
  have aux := p.associate (comm ka) klm am
  exact hg_mul_right p (hg_scaled_valid sc).2 (hg_mul_left p aa sc ka) sc kl aux

theorem hg_nonnull (p : Spine Q e f o) (comm : Abelian Q e f)
    (aa : hg_form Q e f s A A a) (sc : hg_scale Q e f k A C)
    (na : ¬ Origin Q a) (nk : ¬ Origin Q k) :
    ∃ b, hg_form Q e f s C C b ∧ ¬ Origin Q b := by
  have rk := (product_axes sc.1).1
  obtain ⟨_,kl⟩ := adjoint_exists p rk
  obtain ⟨_,klm⟩ := p.product rk kl.1
  obtain ⟨_,am⟩ := p.product (hg_adj p aa aa).1 (product_axis klm)
  exact ⟨_,hg_scaled_norm p comm aa sc kl klm am,p.product_nonzero na
    (p.product_nonzero nk (kl.live p nk) klm) am⟩

#print axioms hg_chain
#print axioms hg_mul_right
#print axioms hg_add_right
#print axioms hg_scaled_norm
#print axioms hg_nonnull

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

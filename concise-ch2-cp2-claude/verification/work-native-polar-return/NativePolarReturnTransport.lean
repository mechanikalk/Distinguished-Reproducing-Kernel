import NativePolarReturnCanonical
import NativePolarReturnTests

/-! Reading back an equivalent relation preserves the very same witnesses, with no choice of representatives. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem turn_under (g : Equivalent Q P) (h : Turn Q D) : Turn P D := by
  obtain ⟨m,⟨z,r,u⟩,v,k⟩ := h
  exact ⟨parallel_under g m,⟨z,(g.origin z).mp r,u⟩,
    fun x y z a b => (g.row x z).mp (v x y z a b),
    fun t => k (fun x y a => (g.row x y).mpr (t x y a))⟩

theorem half_under (g : Equivalent Q P) (x y : X) : HalfTurn Q x y ↔ HalfTurn P x y :=
  exists_congr fun _ => and_congr ⟨turn_under g,turn_under g.reverse⟩ Iff.rfl

theorem ReturnsCorner.under (g : Equivalent Q P) (h : ReturnsCorner Q e f o D) :
    ReturnsCorner P e f o D := by
  obtain ⟨⟨b,r⟩,x,y,c,k,u⟩ := h
  refine ⟨⟨⟨b.left,b.right,fun v w => (g _ _).symm.trans ((b.edge v w).trans (g _ _))⟩,?_⟩,
    x,y,⟨(g.same _ _ _).mp c.1,(g.same _ _ _).mp c.2⟩,
    ⟨(g.same _ _ _).mp k.1,(g.same _ _ _).mp k.2⟩,u⟩
  intro M m mo t a b z mt v w
  exact (and_congr (g.radial e a) (g t a)).symm.trans
    ((r (parallel_under g.reverse m) mo mt v w).trans (half_under g e z))

theorem graph_under (g : Equivalent Q P) (x y : X) :
    ReturnGraph Q e f o x y ↔ ReturnGraph P e f o x y :=
  exists_congr fun _ => and_congr ⟨ReturnsCorner.under g,ReturnsCorner.under g.reverse⟩ Iff.rfl

theorem ReturnsCorner.coherent (h : RealizesTable Q e f o K) (r : ReturnsCorner Q e f o D) :
    CoherentMove D Q Q e e K K :=
  (coherent_iff h h).mpr ((state_iff h h).mpr ⟨r.1.1,r.unit h.spine⟩)

#print axioms turn_under
#print axioms half_under
#print axioms ReturnsCorner.under
#print axioms graph_under
#print axioms ReturnsCorner.coherent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

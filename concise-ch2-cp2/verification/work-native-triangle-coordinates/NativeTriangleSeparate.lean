import NativeTriangleComponents
import NativeTriangleBlind

/-! Three readings determine a scalar. For the converse it suffices to separate antipodal points using the two readings off the origin. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


def ThreeMarks (A : X → X → X → Prop) (e o i x y : X) :=
  TwoMarks A e o x y ∧ ∃ z, A x i z ∧ A y i z

def ResolvesRay (A : X → X → X → Prop) (Q : X → X → Prop) (e o i : X) :=
  ∀ {x y}, Radial Q e x → Radial Q e y → ThreeMarks A e o i x y → x=y

theorem trace_match (p : Spine Q e f o) (g : SamePolynomial Q e f x y)
    (r : HalfTrace Q e f x a) (s : HalfTrace Q e f y b) : a=b := by
  obtain ⟨_,_,_,_,ax,ay,_,_,tx,ty⟩ := g
  obtain ⟨_,_,k,t,d⟩ := r
  obtain rfl := adjoint_unique p ax k
  exact HalfTrace.unique p (x:=y) ⟨_,_,ay,ty,p.incidence.single p.moves t tx ▸ d⟩ s

variable (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
include h vA

theorem shifted_marks (ai : Adjoint Q e f i j) (ij : Times Q e f i j e)
    (m : ThreeMarks A e o i x y) (xj : Times Q e f x j r) (yj : Times Q e f y j s) :
    SamePolynomial Q e f r s := by
  have p := h.spine
  obtain ⟨_,_,_,_,ax,ay,xu,yv,_,_⟩ :=
    (marks_iff h vA (product_axes xj).1 (product_axes yj).1).mp m.1
  obtain ⟨_,iu⟩ := p.product ai.radial ax.1
  obtain ⟨_,iv⟩ := p.product ai.radial ay.1
  have ar := ax.product p (ai.reverse p) xj iu
  have as' := ay.product p (ai.reverse p) yj iv
  have rc := third_product p ij xu xj iu
  have sd := third_product p ij yv yj iv
  obtain ⟨z,xz,yz⟩ := m.2
  exact (marks_iff h vA ar.radial as'.radial).mp
    ⟨(marks_origin h vA (line_pair p ar.radial ar rc) (line_pair p as'.radial as' sd)).mpr rfl,
     z,(third_label h vA ai ij ax xu xj iu z).mp xz,(third_label h vA ai ij ay yv yj iv z).mp yz⟩

theorem three_distinguish (c : Abelian Q e f) (phase : AxialPhase Q e f o i) :
    ResolvesRay A Q e o i := by
  intro x y rx ry m
  have p := h.spine
  obtain ⟨_,_,d⟩ := cartesian_exists p c phase rx
  obtain ⟨_,_,g⟩ := cartesian_exists p c phase ry
  obtain ⟨_,ai,ij,z⟩ := phase
  obtain ⟨_,xj⟩ := p.product rx ai.1
  obtain ⟨_,yj⟩ := p.product ry ai.1
  obtain ⟨a,b⟩ := (Cartesian.components p c ai ij z xj).mp d
  obtain ⟨u,v⟩ := (Cartesian.components p c ai ij z yj).mp g
  obtain rfl := trace_match p ((marks_iff h vA rx ry).mp m.1) a u
  obtain rfl := trace_match p (shifted_marks h vA ai ij m xj yj) b v
  exact d.single p g

theorem resolves_opposites (r : ResolvesRay A Q e o i) : SeparateOpposites A Q e i := by
  intro x y rx ry half same third
  have p := h.spine
  have oo := half_of_sum p ((Seed.moves p.incidence p.moves).plus_zero (zero_axis p.origin) p.origin)
  obtain ⟨_,z⟩ := (graph_local h vA).1 o x
  exact r rx ry ⟨⟨⟨_,z,(half_reading h vA oo half _).mp z⟩,same⟩,third⟩

#print axioms ThreeMarks
#print axioms ResolvesRay
#print axioms trace_match
#print axioms shifted_marks
#print axioms three_distinguish
#print axioms resolves_opposites
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

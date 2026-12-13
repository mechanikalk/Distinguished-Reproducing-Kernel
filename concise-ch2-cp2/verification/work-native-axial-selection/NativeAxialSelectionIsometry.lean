import NativeAxialSelectionRotation
import NativeAxialSelectionRead
import NativeAxialSelectionTrace

/-! On the marked ray, invariance of origin labels under ray-preserving bridges tests commutation of each unit scalar with each scalar norm. -/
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

def RadialLabels (A : X → X → X → Prop) (Q : X → X → Prop) (e o : X) :=
  ∀ D, Bridge Q Q D → (∀ {a b}, D a b → Radial Q a b) →
    ∀ {x y}, Radial Q e x → D x y → ∀ z, A o x z → A o y z

theorem unit_norm_commute (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (s : RadialLabels A Q e o) (a : Adjoint Q e f i j) (ij : Times Q e f i j e)
    (ax : Adjoint Q e f x u) (xu : Times Q e f x u t) : CommutesAt Q e f i t := by
  have p := h.spine
  have ni : ¬ Origin Q i := by
    intro hi
    obtain rfl := p.pin hi
    exact p.unit (p.incidence.rays.single (p.times_zero_left a.1) ij ▸ p.origin)
  obtain ⟨_,m,mo,mi⟩ := p.normalize a.radial ni
  have d := phase_radial p m mo (unit_parallel_bridge p h.anchor m mo mi a ij)
  obtain ⟨_,mx⟩ := m.total x
  obtain ⟨_,_,y,g,_,dy,row⟩ := move_scale p m mo mi mx
  have dx := And.intro (g.ray dy) (show SaturateRows Q _ x y from ⟨_,mx,fun k => (row k).symm⟩)
  have dm := phase_parallel p d (fun r => r.1)
  have di := And.intro a.radial (show SaturateRows Q _ e i from ⟨_,mi,fun _ => Iff.rfl⟩)
  have xx := line_pair p ax.radial ax xu
  obtain ⟨_,it⟩ := p.product a.radial xx.1
  obtain ⟨_,itj⟩ := p.product (product_axis it) a.1
  have yy := pair_move p dm dm (p.bridge_pin d) (p.bridge_pin d) di di a dx dx xx it itj
  obtain ⟨z,l⟩ := (graph_local h vA).1 o x
  obtain rfl := (marks_origin h vA xx yy).mp ⟨z,l,s _ d (fun r => r.1) ax.radial dx z l⟩
  obtain ⟨_,ti⟩ := p.product xx.1 a.radial
  have eq := p.cancel_right (a.live p ni) (p.associate ti ij (p.unit_right xx.1)) itj
  exact ⟨_,it,eq ▸ ti⟩

theorem radial_labels_iff (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A) :
    RadialLabels A Q e o ↔
      ∀ {i j x u t}, Adjoint Q e f i j → Times Q e f i j e →
        Adjoint Q e f x u → Times Q e f x u t → CommutesAt Q e f i t := by
  refine ⟨fun s _ _ _ _ _ => unit_norm_commute h vA s,?_⟩
  intro c D d r x y rx dx z l
  have p := h.spine
  have m := phase_parallel p d r
  obtain ⟨i,di⟩ := d.left e
  obtain ⟨j,a⟩ := adjoint_exists p (r di)
  obtain ⟨_,ij⟩ := p.product a.radial a.1
  obtain rfl := pair_unique p (line_pair p a.radial a ij) (image_norm p h.anchor d di)
  obtain ⟨_,ax⟩ := adjoint_exists p rx
  obtain ⟨_,xu⟩ := p.product rx ax.1
  obtain ⟨_,it,ti⟩ := c a ij ax xu
  have xx := line_pair p rx ax xu
  have yy := pair_move p m m (p.bridge_pin d) (p.bridge_pin d) di di a dx dx xx it
    (p.associate ti ij (p.unit_right xx.1))
  obtain ⟨w,k,b⟩ := (marks_origin h vA xx yy).mpr rfl
  obtain ⟨_,_,g,_⟩ := h.arithmetic.values o x
  have v := measurement_values (A:=A) h g
  rcases vA with s|s
  · exact (((v.1 s w).mp k).trans ((v.1 s z).mp l).symm) ▸ b
  exact (((v.2 s w).mp k).trans ((v.2 s z).mp l).symm) ▸ b

theorem radial_labels (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (c : Abelian Q e f) : RadialLabels A Q e o := by
  apply (radial_labels_iff h vA).mpr
  intro i j x u t a _ _ xu
  obtain ⟨_,it⟩ := h.spine.product a.radial (product_axis xu)
  exact ⟨_,it,c it⟩

#print axioms RadialLabels
#print axioms unit_norm_commute
#print axioms radial_labels_iff
#print axioms radial_labels
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

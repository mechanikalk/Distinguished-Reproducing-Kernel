import NativeIntrinsicTestRay

/-! Origin labels determine diagonal forms. A correspondence of incidence that fixes the pivot must then fix every scalar norm. -/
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


def CentralLabels (A : X → X → X → Prop) (D : X → X → Prop) (o : X) :=
  ∀ {x y}, D x y → ∀ z, A o x z ↔ A o y z

theorem marked_value (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (c : CentralLabels A D o) (dx : D x u) (xx : Projective.form Q e true x x a) :
    Projective.form Q e true u u a := by
  obtain ⟨z,k⟩ := (graph_local h vA).1 o x
  have p := h.spine
  have ra := (form_hermitian p xx xx).radial
  exact origin_denominator h vA (pair_zero_left p x) (origin_form p o) xx (p.unit_left ra)
    k ((c dx z).mp k)

theorem marked_diagonal (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (_d : Bridge Q Q D) (_de : D e e) (c : CentralLabels A D o) (dx : D x u)
    (xx : Projective.form Q e true x x a) : Projective.form Q e true u u a :=
  marked_value h vA c dx xx

theorem marked_pair (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (c : CentralLabels A D o) (dx : D x u) (xx : Projective.pairing Q e x x a) :
    Projective.pairing Q e u u a := by
  have p := h.spine
  have ops := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  obtain ⟨b,s⟩ := ops.sum_exists p.origin (.inl rfl) xx.1
  obtain ⟨t,w,k⟩ := marked_value (a:=b) h vA c dx ⟨_,xx,(add _ _ _).mpr s⟩
  exact ops.cancel p.origin ((add _ _ _).mp k) s ▸ w

theorem marked_fix (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (d : Bridge Q Q D) (de : D e e) (c : CentralLabels A D o) (sq : SquareValue Q e f a) :
    D a a := by
  obtain ⟨x,_,adj,m⟩ := sq
  have p := h.spine
  have xx := line_pair p adj.radial adj m
  obtain ⟨_,dx⟩ := d.left x
  obtain ⟨_,da⟩ := d.left a
  have eq := pair_unique p ((carry_pairing p p d de dx dx da).mp xx)
    (marked_pair h vA c dx xx)
  exact eq ▸ da

theorem marked_iff (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (d : Bridge Q Q D) (de : D e e) :
    CentralLabels A D o ↔ ∀ a, SquareValue Q e f a → D a a := by
  refine ⟨fun c _ => marked_fix h vA d de c,?_⟩
  intro fix x u dx z
  have p := h.spine
  obtain ⟨a,_,xx,_⟩ := pair_value p x x
  have uu := (carry_pairing p p d de dx dx (fix _ (diagonal_square p h.anchor xx))).mp xx
  obtain ⟨b,s⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (.inl rfl) xx.1
  have add := (p.incidence.projective_plus p.moves _ _ _).mpr s
  have bal {y} (yy : Projective.pairing Q e y y a) (q t : X) :=
    measure_balance p h.anchor (origin_form p o) (y:=y) (b:=b) ⟨_,yy,add⟩
      (origin_form p y) (form_origin p y) (p.unit_left s.1) (p.unit_left (.inl rfl)) (q:=q) (t:=t)
  have both (q t : X) := (bal xx q t).trans (bal uu q t).symm
  rcases vA with g|g
  · exact (g _ _ _).trans ((exists_congr fun _ => both z _).trans (g _ _ _).symm)
  exact (g _ _ _).trans ((exists_congr fun _ => both _ z).trans (g _ _ _).symm)

#print axioms CentralLabels
#print axioms marked_value
#print axioms marked_diagonal
#print axioms marked_pair
#print axioms marked_fix
#print axioms marked_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

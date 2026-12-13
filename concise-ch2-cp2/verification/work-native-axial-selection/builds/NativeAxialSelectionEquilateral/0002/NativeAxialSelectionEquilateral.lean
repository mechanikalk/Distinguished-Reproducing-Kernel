import NativeAxialSelectionRead

/-! Equilateral readings in the marked direction characterize unit norm and zero trace using ordered products. -/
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


def EquilateralAt (A : X → X → X → Prop) (e o x : X) :=
  ∃ z, A o e z ∧ A o x z ∧ A x e z

def AxialPhase (Q : X → X → Prop) (e f o x : X) :=
  ∃ y, Adjoint Q e f x y ∧ Times Q e f x y e ∧ Plus Q e f x y o

variable (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
include h vA

theorem equilateral_target (adj : Adjoint Q e f x y) (unit : Times Q e f x y e)
    (tr : Plus Q e f x y b) (oe : A o e z) : A x e z ↔ b=o := by
  have p := h.spine
  have ops := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨a,two⟩ := ops.sum_exists p.origin re re
  have inc := (p.incidence.projective_plus p.moves _ _ _).mpr two
  have ee : Projective.form Q e true e e a := ⟨_,p.unit_pair re,inc⟩
  have xx : Projective.form Q e true x x a := ⟨_,line_pair p adj.radial adj unit,inc⟩
  obtain ⟨q,t,base,_⟩ := h.arithmetic.values o e
  obtain ⟨ta,shift⟩ := (measure_balance p h.anchor (origin_form p o) ee
    (origin_form p e) (form_origin p e) (p.unit_left two.1) (p.unit_left re)).mp base
  obtain ⟨_,aa⟩ := p.product two.1 two.1
  have scale := mul_chain p ta aa (p.unit_left two.1)
  obtain ⟨_,_,w,_,xe,ex,cross,eb,last⟩ := marks_expand p adj unit tr
  have bal {q} := measure_balance p h.anchor xx ee xe ex aa cross (q:=q) (t:=t)
  constructor
  · intro k
    obtain ⟨_,m⟩ := shared_ratio h vA base oe k
    have wt := (bal.mp ((h.arithmetic.compact _ _ _ _).mpr m)).1
    obtain rfl := p.incidence.rays.single wt scale
    have eq := ops.cancel p.origin (ops.commute p.origin last) two
    exact ops.cancel p.origin eb (eq.symm ▸ ops.plus_zero re p.origin)
  intro zero
  have eq0 := ops.single p.origin (zero ▸ eb) (ops.plus_zero re p.origin)
  have eq := ops.single p.origin two (eq0 ▸ last)
  have now : RowMeasure Q e f o x e q t := bal.mpr ⟨eq ▸ scale,shift⟩
  have k := measurement_values (A:=A) h base
  have l := measurement_values (A:=A) h now
  exact vA.elim (fun v => (l.1 v z).mpr ((k.1 v z).mp oe))
    (fun v => (l.2 v z).mpr ((k.2 v z).mp oe))

theorem equilateral_iff (rx : Radial Q e x) :
    EquilateralAt A e o x ↔ AxialPhase Q e f o x := by
  have p := h.spine
  have ee := p.unit_pair (.inl rfl)
  constructor
  · rintro ⟨z,oe,ox,xe⟩
    obtain ⟨_,adj⟩ := adjoint_exists p rx
    obtain ⟨_,m⟩ := p.product rx adj.1
    obtain rfl := (marks_origin h vA ee (line_pair p rx adj m)).mp ⟨z,oe,ox⟩
    obtain ⟨_,tr⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin rx adj.1
    exact ⟨_,adj,m,(equilateral_target h vA adj m tr oe).mp xe ▸ tr⟩
  rintro ⟨_,adj,m,tr⟩
  obtain ⟨z,oe,ox⟩ := (marks_origin h vA ee (line_pair p rx adj m)).mpr rfl
  exact ⟨z,oe,ox,(equilateral_target h vA adj m tr oe).mpr rfl⟩

#print axioms EquilateralAt
#print axioms AxialPhase
#print axioms equilateral_target
#print axioms equilateral_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

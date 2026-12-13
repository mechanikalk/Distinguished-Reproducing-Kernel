import NativeTranslationDraw

/-! Read a Gram matrix by movements. The diagonal product is nonzero. The two measurements solve cross multiplication and the complement equation. -/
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

def NearForm (Q : X → X → Prop) (e f o x y z : X) :=
  ∃ a, ReadPair Q e o x y a ∧ ShiftAdd Q e f o e a z

def FarForm (Q : X → X → Prop) (e f o x y z : X) :=
  ∃ a, ReadPair Q e o x y a ∧ ShiftAdd Q e f o a z e

def ReadGram (Q : X → X → Prop) (e f o : X) (H : X → X → X → Prop) (x y q t : X) :=
  ∃ u v a b d c, H x x u ∧ H y y v ∧ H x y a ∧ H y x b ∧
    CentreMul Q e f o u v d ∧ ¬ Origin Q d ∧ CentreMul Q e f o a b c ∧
    CentreMul Q e f o t d c ∧ ShiftAdd Q e f o t q e

def MotionQ (Q : X → X → Prop) (e f o x y q : X) :=
  ∃ t, ReadGram Q e f o (NearForm Q e f o) x y q t

def MotionT (Q : X → X → Prop) (e f o x y t : X) :=
  ∃ q, ReadGram Q e f o (NearForm Q e f o) x y q t

variable (p : Spine Q e f o)
include p

theorem near_form (x y z : X) :
    NearForm Q e f o x y z ↔ Projective.form Q e true x y z :=
  exists_congr fun a => and_congr (read_pair p x y a) (shift_add p e a z)

theorem far_form (x y z : X) :
    FarForm Q e f o x y z ↔ Projective.form Q e false x y z :=
  exists_congr fun a => and_congr (read_pair p x y a) (shift_add p a z e)

theorem read_gram {sign : Bool} (anchor : Anchor Q e) (h : Agree A (Projective.form Q e sign))
    (x y q t : X) : ReadGram Q e f o A x y q t ↔ Projective.metric Q e sign x y q t := by
  have add := shift_add p
  have mul := centre_mul p
  have times := p.incidence.projective_times p.moves
  constructor
  · rintro ⟨u,v,a,b,d,c,xx,yy,xy,yx,diag,nd,cross,td,sum⟩
    have uv := (mul _ _ _).mp diag
    have ab := (mul _ _ _).mp cross
    have div := (times _ _ _).mp ((mul _ _ _).mp td)
    obtain ⟨_,_,_,inv,_,_⟩ := p.two_sided_inverse (product_axes div).2 nd
    have l := (h _ _ _).mp xy
    have r := (h _ _ _).mp yx
    exact ⟨_,⟨_,(h _ _ _).mp xx,_,(h _ _ _).mp yy,uv⟩,_,(times _ _ _).mpr inv,_,l,_,
      (projective_star_iff p).mpr (adjoint_conjugate p anchor (form_hermitian p l r)),
      _,ab,(times _ _ _).mpr (p.inverse_undo_right inv div),(add _ _ _).mp sum⟩
  rintro ⟨d,⟨_,xx,_,yy,uv⟩,_,inv,_,xy,_,conj,_,ab,cr,sum⟩
  obtain ⟨_,_,yx,_⟩ := form_value p sign y x
  have cj := (conjugate_iff p anchor).mp ((projective_star_iff p).mp conj)
  obtain rfl := adjoint_unique p cj (form_hermitian p xy yx)
  have ir := (times _ _ _).mp inv
  have nd : ¬ Origin Q d := by
    intro hz
    obtain rfl := p.pin hz
    exact p.unit ((p.incidence.rays.single ir (p.times_zero_left (product_axes ir).2)).symm ▸ p.origin)
  obtain ⟨_,_,_,_,ri,one⟩ := p.two_sided_inverse (product_axes ir).1 nd
  obtain rfl := one _ (.inl ir)
  have td := p.inverse_undo_right ri ((times _ _ _).mp cr)
  exact ⟨_,_,_,_,_,_,(h _ _ _).mpr xx,(h _ _ _).mpr yy,(h _ _ _).mpr xy,(h _ _ _).mpr yx,
    (mul _ _ _).mpr uv,nd,(mul _ _ _).mpr ab,(mul _ _ _).mpr ((times _ _ _).mpr td),
    (add _ _ _).mpr sum⟩

#print axioms NearForm
#print axioms FarForm
#print axioms ReadGram
#print axioms MotionQ
#print axioms MotionT
#print axioms near_form
#print axioms far_form
#print axioms read_gram
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

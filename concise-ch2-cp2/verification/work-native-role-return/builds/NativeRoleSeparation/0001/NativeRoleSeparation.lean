import NativeRoleDouble

/-! The two degrees can be distinguished by comparing opposite input factors, even though a cell can carry both labels. -/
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


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

theorem mixed_form (p : Spine Q e f o) (a : Anchor Q e) (form : Projective.form Q e true x y b)
    (h j z : X) : TwoPowers Q e f o h j x y z ↔ MixedPower Q e f h j b z := by
  have eq (i : X) : AtIndex Q e f o i x y z ↔ StripPower Q e f b i z := by
    have step := row_factor p a x y
    refine ⟨?_,fun v => ⟨b,(step b).mpr form,v⟩⟩
    rintro ⟨u,f,k⟩
    obtain ⟨_,_,_,one⟩ := form_value p true x y
    exact (one u ((step u).mp f)).trans (one b form).symm ▸ k
  exact or_congr (eq h) (eq j)

theorem mixed_spectrum (p : Spine Q e f o) (a : Anchor Q e)
    (r : CoLabel (TwoPowers Q e f o h j) z w) (rx : Radial Q e b) :
    MixedPower Q e f h j b z ↔ MixedPower Q e f h j b w := by
  obtain ⟨x,v⟩ := (Seed.moves p.incidence p.moves).solve p.origin
    (show Radial Q e e from .inl rfl) rx
  have m := mixed_form p a (p.unit_form v) h j
  exact (m z).symm.trans ((r x e).trans (m w))

theorem mixed_role (d : DualTests Q e f o) (two : Plus Q e f e e h)
    (three : Plus Q e f h e j) (r : Role (TwoPowers Q e f o h j) z w) : z=w := by
  rcases r with k|⟨⟨x,y,use⟩,same⟩
  · exact k
  have p := d.1.geometry.spine
  have a := d.1.geometry.anchor
  have c : Abelian Q e f := (dilation_abelian p a).mp d.2
  obtain ⟨b,rb,l,_⟩ := form_value p true x y
  obtain ⟨v,s⟩ := (Seed.moves p.incidence p.moves).solve p.origin rb (zero_axis p.origin)
  have rv := ((p.incidence.projective_plus p.moves _ _ _).mpr s).2.1
  have eq := mixed_spectrum p a same rb
  have step := mixed_intersection p a c two three s
  have sq := (step z).symm.trans ((and_congr eq (mixed_spectrum p a same rv)).trans (step w))
  have ar := shear_arithmetic p a c
  have mh := mark_add p (depth_unit p) (depth_unit p) two
  obtain ⟨_,_,_,u⟩ := ar.iterate rb mh
  obtain ⟨_,_,_,k⟩ := ar.iterate rb (mark_add p mh (depth_unit p) three)
  have hit := (mixed_form p a l h j z).mp use
  have other := eq.mp hit
  rcases hit with b|t
  · exact (u _ b).trans (u _ (sq.mp b)).symm
  rcases other with b|t'
  · exact (u _ (sq.mpr b)).trans (u _ b).symm
  exact (k _ t).trans (k _ t').symm

theorem mixed_participation (d : DualTests Q e f o) (two : Plus Q e f e e h)
    (three : Plus Q e f h e j) : Equivalent Q (Participation (TwoPowers Q e f o h j)) := by
  have g := (two_return d two three).1.1.1
  have a : AdmitsRoles Q (TwoPowers Q e f o h j) := by
    refine ⟨g.2.1,fun _ _ => g.spine.symmetric,?_⟩
    intro z w r
    obtain rfl := mixed_role d two three r
    exact fun _ => Iff.rfl
  exact fun x y => ⟨fun k => participate ((g.edges x y).mp k),a.least⟩

#print axioms mixed_form
#print axioms mixed_spectrum
#print axioms mixed_role
#print axioms mixed_participation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

import NativeTranslationFlat

/-! At the pivot the two recorded columns give a cubic label before commutation or normalization has been proved. -/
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

variable (p : Spine Q e f o)
include p

theorem unit_deflection (_r : Radial Q e a) (v : Plus Q e f e a t) :
    Deflect Q e a e e t := by
  have id : Dilation Q Eq :=
    ⟨fun _ => ⟨_,rfl⟩,fun x => .inl x,by rintro _ _ _ _ _ _ g rfl rfl; exact g⟩
  exact (deflect_iff p).mpr ⟨e,a,p.unit_pair (.inl rfl),
    ⟨.inl rfl,Eq,a,id,rfl,rfl,fun _ => Iff.rfl⟩,
    ((p.incidence.projective_plus p.moves _ _ _).mpr v).2.2.2⟩

theorem high_deflection (a : X) : Deflect Q e a e f f := by
  have pair := Reproduction.silent_pair (x:=f) (y:=e) p
    (fun w r hit => p.origin w ((p.high w r).mpr hit))
  have d : Dilation Q (fun _ z => z=o) := by
    refine ⟨fun _ => ⟨o,rfl⟩,?_,?_⟩
    · rintro _ _ rfl
      exact zero_axis p.origin
    · rintro _ _ _ _ _ _ _ rfl rfl
      exact ident
  have m := (p.incidence.point_sum p.moves).toProbeSum
  exact (deflect_iff p).mpr ⟨o,o,pair,⟨zero_axis p.origin,_,o,d,rfl,rfl,fun _ => Iff.rfl⟩,
    _,m,(m.zero p.origin f).2⟩

theorem recorded_power (r : Radial Q e a) (v : Plus Q e f e a t) :
    ∃ u z, Recorded Q e f a e z ∧ Times Q e f t t u ∧ Times Q e f t u z := by
  have h := form_follow p (p.unit_form v)
  have rt := ((p.incidence.projective_plus p.moves _ _ _).mpr v).2.2.1
  obtain ⟨_,m,me⟩ := p.moves.dilations t rt
  have se : ProjectiveScale Q e t e t := ⟨rt,_,t,m,me,me,fun _ => Iff.rfl⟩
  obtain ⟨u,st⟩ := scale_full p rt t
  obtain ⟨w,sf⟩ := scale_full p rt f
  have tt := scaled_value p rt st
  obtain ⟨z,su⟩ := scale_full p rt u
  have g := generated_stable Q e f
  have l := g.second (g.first (g.first g.seed se se) st st) sf su
  exact ⟨u,z,⟨u,w,⟨_,_,unit_deflection p r v,h,st⟩,
    ⟨_,_,high_deflection p a,h,sf⟩,l⟩,tt,scaled_value p (product_axis tt) su⟩

theorem collapse_at_unit (r : Radial Q e a) (k : ∀ z, Recorded Q e f a e z → z=o) :
    Plus Q e f e a o := by
  obtain ⟨t,v⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (.inl rfl) r
  obtain ⟨_,_,g,tt,tu⟩ := recorded_power p r v
  rcases p.split ((p.incidence.projective_plus p.moves _ _ _).mpr v).2.2.1 with z|n
  · exact p.pin z ▸ v
  exact (p.product_nonzero n (p.product_nonzero n n tt) tu ((k _ g).symm ▸ p.origin)).elim

#print axioms unit_deflection
#print axioms high_deflection
#print axioms recorded_power
#print axioms collapse_at_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

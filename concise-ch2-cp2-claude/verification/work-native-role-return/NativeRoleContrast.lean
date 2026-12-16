import NativeRoleMixed
import NativeRoleAlternative

/-! Two distinct returning alternatives at fixed geometry, with exactly the same full label-preserving motions and the same incidence in both readings. -/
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

theorem mixed_symmetries (g : DualTests Q e f o)
    (two : Plus Q e f e e h) (three : Plus Q e f h e j) (D : X → X → Prop) :
    Transport (TwoPowers Q e f o h j) D ↔ ProbeSymmetry Q D := by
  let K := TwoPowers Q e f o h j
  have v0 := (two_return g two three).1.1
  have n := v0.1
  have p := n.spine
  have a := n.contact
  have lift {M : X → X → Prop} (k : ProbeSymmetry Q M) : Transport K M :=
    ⟨k.1,k.2.1,fun l r => n.probes _ _ _ _ (k.2.2 l r)⟩
  refine ⟨fun d => ?_,lift⟩
  obtain ⟨v,dv⟩ := d.1 e
  have nv := normal_image (n.bridge d) dv (normal_axes p a).1
  obtain ⟨M,b,mv⟩ := normal_probe p a v0.order nv
  have k := lift b
  have inv : Transport K (Reverse M) :=
    ⟨k.2.1,k.1,fun l r z => (k.2.2 l r z).symm⟩
  have stab := mixed_unit_motion g two three (label_chain d inv) ⟨v,dv,mv⟩
  refine ⟨d.1,d.2.1,?_⟩
  intro x y u w xu yw
  obtain ⟨i,iu⟩ := b.2.1 u
  obtain ⟨j,jw⟩ := b.2.1 w
  have first := stab.2.2 (x:=x) (y:=y) (u:=i) (v:=j) ⟨u,xu,iu⟩ ⟨w,yw,jw⟩
  exact fun H h => (first H h).trans (b.2.2 iu jw H h)

theorem mixed_alternative (d : DualTests Q e f o)
    (two : Plus Q e f e e h) (three : Plus Q e f h e j) :
    let K := TwoPowers Q e f o h j
    Alternative Q K e f o ∧ (∀ D, Transport K D ↔ Transport (Renew Q e f o) D) ∧
      Subtable (Renew Q e f o) K ∧ ¬ Irredundant Q K e f o ∧
      ∃ t u, K e e t ∧ K e e u ∧ t≠u ∧ ¬ Renew Q e f o e e t := by
  obtain ⟨r,no⟩ := two_return d two three
  exact ⟨alternative_iff.mpr ⟨r,mixed_participation d two three⟩,
    fun D => (mixed_symmetries d two three D).trans ((renew_output d).1.symmetries D).symm,
    (renew_observed d).least r,fun v => no (irredundant_iff.mp v),two_labels d two three⟩

theorem extra_alternative (d : DualTests Q e f o) :
    ∃ K L, Irredundant Q K e f o ∧ Alternative Q L e f o ∧
      (∀ D, Transport K D ↔ Transport L D) ∧
      Subtable K L ∧ ¬ Subtable L K ∧ ¬ Irredundant Q L e f o := by
  have p := d.1.geometry.spine
  have add := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨_,two⟩ := add.sum_exists p.origin re re
  obtain ⟨_,three⟩ := add.sum_exists p.origin two.1 re
  obtain ⟨v,s,inc,no,t,_,k,_,_,miss⟩ := mixed_alternative d two three
  have r := renew_observed d
  have small := irredundant_iff.mpr
    (minimal_observed_iff.mpr ⟨r,r.tests_iff.mpr d⟩)
  exact ⟨_,_,small,v,fun D => (s D).symm,inc,fun sub => miss (sub e e t k),no⟩

#print axioms mixed_symmetries
#print axioms mixed_alternative
#print axioms extra_alternative
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

import NativeHomogeneousKernel

/-! The selected length and label are points computed using the same shears. Every balanced positive run shares the same index. -/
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

variable {h : X}

structure SpreadWidth (Q : X → X → Prop) (e f o h j t : X) : Prop where
  tick : StripSum Q e f e e h
  width : StripSum Q e f h e j
  stops : AdmissibleEnd Q e f o h t
  endpoint : ∀ v, AdmissibleEnd Q e f o h v ↔ v=t
  selected : ∀ k, StripPower Q e f h k t ↔ k=j
  output : ∀ b, Radial Q e b → ∀ z, PanelTrack Q e f o b h z t ↔ StripPower Q e f b j z
  kernel : ∀ x, Radial Q e x → ∀ b, StripSum Q e f e x b → ∀ z,
    SpreadKernel Q e f o x e z ↔ StripPower Q e f b j z

theorem MeasuredPlane.arithmetic (g : MeasuredPlane Q e f o) : ShearArithmetic Q e f :=
  let d := measured_iff.mp g
  let k := d.1.geometry
  shear_arithmetic k.spine k.anchor ((dilation_abelian k.spine k.anchor).mp d.2)

theorem measured_width (g : MeasuredPlane Q e f o) :
    ∃ h j t, SpreadWidth Q e f o h j t := by
  have d := measured_iff.mp g
  have p := d.1.geometry.spine
  have a := d.1.geometry.anchor
  have c : Abelian Q e f := (dilation_abelian p a).mp d.2
  obtain ⟨h,i,t,two,sq,cu⟩ := diagonal_exists p
  obtain ⟨j,three⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin two.1
    (show Radial Q e e from .inl rfl)
  have stop := (end_iff p a c two sq cu).mpr rfl
  have eval := (end_width p a c two stop).mpr three
  have ar := g.arithmetic
  have read {b} (rb : Radial Q e b) (z : X) :=
    (panel_track_at (z:=z) p a c two rb eval).trans (ar.powers b j z).symm
  refine ⟨h,j,t,(ar.plus _ _ _).mpr two,(ar.plus _ _ _).mpr three,stop,
    fun _ => end_iff p a c two sq cu,?_,fun _ r => read r,?_⟩
  · intro k
    exact (ar.powers _ _ _).trans ((end_width p a c two stop).trans
      ⟨fun v => p.incidence.single p.moves v three,fun eq => eq.symm ▸ three⟩)
  intro x rx b plus z
  have ex := (ar.plus _ _ _).mp plus
  have add := p.incidence.projective_plus p.moves
  refine (spread_kernel g x e z).trans ((column_value p rx z).trans (Iff.trans ?_
    ((panel_track_iff p a c two sq cu ex).symm.trans (read ex.1 z))))
  exact ⟨fun ⟨_,s,k⟩ => p.incidence.single p.moves ((add _ _ _).mp s) ex ▸ k,
    fun k => ⟨_,(add _ _ _).mpr ex,k⟩⟩

theorem SpreadWidth.unique (g : MeasuredPlane Q e f o)
    (l : SpreadWidth Q e f o h j t) (r : SpreadWidth Q e f o a b v) :
    h=a ∧ j=b ∧ t=v := by
  have p := (measured_iff.mp g).1.geometry.spine
  have plus := g.arithmetic.plus
  have same {x y z w} (u : StripSum Q e f x y z) (v : StripSum Q e f x y w) :=
    p.incidence.single p.moves ((plus _ _ _).mp u) ((plus _ _ _).mp v)
  obtain rfl := same l.tick r.tick
  exact ⟨rfl,same l.width r.width,(r.endpoint _).mp l.stops⟩

theorem joint_marks (g : JointTest K e f o) (r : JointTest K a b v) : o=v ∧ e=a := by
  have ho := g.loose.1
  have p := r.tests.1.geometry.spine
  obtain rfl := p.pin ho
  exact ⟨rfl,(r.origin _).mp ((g.origin _).mpr rfl)⟩

#print axioms SpreadWidth
#print axioms MeasuredPlane.arithmetic
#print axioms measured_width
#print axioms SpreadWidth.unique
#print axioms joint_marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

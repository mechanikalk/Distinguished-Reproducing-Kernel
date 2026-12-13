import NativeCompleteBook

/-! Exact labels fix the powers of every scalar on the unit column. A shift by each generated mark gives a family of comparisons for interpolation. -/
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

variable {D : X → X → Prop}

theorem shift_add_image (p : Spine Q e f o) (b : Bridge Q Q D) (de : D e e)
    (dx : D x u) (dy : D y v) (s : Plus Q e f x y z) (r : Plus Q e f u v w) :
    D z w := by
  obtain ⟨_,dz⟩ := b.left z
  have add := p.incidence.projective_plus p.moves
  have t := (carry_plus p p b de dx dy dz).mp ((add _ _ _).mpr s)
  exact p.incidence.single p.moves ((add _ _ _).mp t) r ▸ dz

theorem shift_mark (p : Spine Q e f o) (b : Bridge Q Q D) (de : D e e)
    (mt : Mark Q e t) : D t t := by
  refine mt (fun u => D u u) ?_ ?_
  · intro u ho
    exact (p.pin ho).symm ▸ p.bridge_pin b
  intro u v du s
  have add := (p.incidence.projective_plus p.moves _ _ _).mp s
  exact shift_add_image p b de du de add add

theorem shift_column (p : Spine Q e f o) (a : Anchor Q e) (s : Plus Q e f e x u) :
    AtIndex Q e f o j x e z ↔ StripPower Q e f u j z := by
  have row := row_factor p a x e
  have form := p.unit_form s
  refine ⟨?_,fun k => ⟨_,(row _).mpr form,k⟩⟩
  rintro ⟨_,f,k⟩
  obtain ⟨_,_,_,unique⟩ := form_value p true x e
  exact (unique _ ((row _).mp f)).trans (unique _ form).symm ▸ k

theorem shift_power (g : SurveyInput Q K e f o) (d : Transport K D) (de : D e e)
    (eq : Agree K (AtIndex Q e f o j)) (ru : Radial Q e u) (du : D u v) :
    StripPower Q e f u j z ↔ StripPower Q e f v j z := by
  have p := g.near.spine
  have b := g.near.bridge d
  have add := p.incidence.projective_plus p.moves
  obtain ⟨x,s⟩ := (Seed.moves p.incidence p.moves).solve p.origin
    (show Radial Q e e from .inl rfl) ru
  obtain ⟨y,dx⟩ := b.left x
  have r := (add _ _ _).mp ((carry_plus p p b de de dx du).mp ((add _ _ _).mpr s))
  have l := (eq x e z).trans (shift_column p g.near.anchor s)
  have k := (eq y e z).trans (shift_column p g.near.anchor r)
  exact l.symm.trans ((d.2.2 dx de z).trans k)

theorem shift_axis (g : SurveyInput Q K e f o) (d : Transport K D) (de : D e e)
    (sep : ∀ j x y, SuccessorPoint Q e j → Radial Q e x → Radial Q e y →
      (∀ t u v z, Mark Q e t → Plus Q e f t x u → Plus Q e f t y v →
        StripPower Q e f u j z → StripPower Q e f v j z) → x=y)
    (rx : Radial Q e x) (dx : D x y) : x=y := by
  have p := g.near.spine
  have b := g.near.bridge d
  obtain ⟨j,mj,eq⟩ := (survey_index.mp g).2
  refine sep j x y mj rx (push_radial p b de dx rx) ?_
  intro t u v z mt s r
  have du := shift_add_image p b de (shift_mark p b de mt) dx s r
  exact (shift_power g d de eq s.1 du).mp

theorem shift_action (g : SurveyInput Q K e f o) (d : Transport K D) (de : D e e)
    (sep : ∀ j x y, SuccessorPoint Q e j → Radial Q e x → Radial Q e y →
      (∀ t u v z, Mark Q e t → Plus Q e f t x u → Plus Q e f t y v →
        StripPower Q e f u j z → StripPower Q e f v j z) → x=y) :
    ProbeSymmetry Q D := by
  have p := g.near.spine
  have b := g.near.bridge d
  refine ⟨d.1,d.2.1,?_⟩
  intro x y u v dx dy
  obtain ⟨z,rz,k,_⟩ := pair_value p x y
  obtain ⟨_,dz⟩ := b.left z
  have l := (carry_pairing p p b de dx dy dz).mp k
  exact (probe_equal p k l).mpr (shift_axis g d de sep rz dz)

#print axioms shift_add_image
#print axioms shift_mark
#print axioms shift_column
#print axioms shift_power
#print axioms shift_axis
#print axioms shift_action
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

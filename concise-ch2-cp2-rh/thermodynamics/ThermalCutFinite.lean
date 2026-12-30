import ThermalCutTotal
import ThermalCutDescent

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- All successful reports yield the earlier measured mode
    difference, and every representative of it is attained. -/
theorem thermal_cut_finite (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bn : IntrinsicSum Q b b n) (low : ro_less Q e o n a)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sg : am_mul Q e o s G u) (rw : am_mul Q e o r W u) :
    ∃ Y B Z, ModeReading Q e o K L a b Y B Z ∧ ro_positive Q e o Z ∧
      ∀ c, ShellTotal Q e o K L a b G W c ↔ SameRow Q c Z := by
  obtain ⟨Y,B,Z,G',W',read,raw,_,pz,cov,comp,test,⟨_,_,upper⟩,all⟩ :=
    thermal_total_family w k' l' ca cb nb bn low
  refine ⟨Y,B,Z,read,pz,?_⟩
  intro c
  constructor
  · rintro ⟨T,cover,law,win,bounds⟩
    obtain ⟨_,_,least⟩ := all T cover law (thermal_cut_window w two three eu sg rw raw win)
    exact thermal_cut_equal w ((bounds Z).mp ((least Z).mpr (thermal_le_same w am_refl)))
      ((least c).mp ((bounds c).mpr (thermal_le_same w am_refl)))
  intro eq
  obtain ⟨_,_,_,two',three',eu',sg',rw'⟩ := raw
  refine ⟨_,cov,comp,thermal_cut_window w two' three' eu' sg' rw'
    ⟨r,s,u,two,three,eu,sg,rw⟩ test,?_⟩
  intro d
  exact (upper d).trans ⟨fun zd => thermal_le_trans w (thermal_le_same w eq) zd,
    fun cd => thermal_le_trans w (thermal_le_same w (am_rev eq)) cd⟩

/-- Even a trial with no specified sign cannot be the least
    upper value on the other side or at equality. -/
theorem thermal_cut_exclude (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b)
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o) (bn : IntrinsicSum Q b b n)
    (hot : SameRow Q a n ∨ ro_less Q e o a n)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sg : am_mul Q e o s G u) (rw : am_mul Q e o r W u) (Z : X) : ¬ ShellTotal Q e o K L a b G W Z := by
  rintro ⟨T,cover,law,win,bounds⟩
  obtain ⟨_,_,_,descent⟩ := thermal_cut_descent w k' l' ca cb na nb bn hot two three eu sg rw
    cover law win
  obtain ⟨c,_,cz,less⟩ := descent Z ((bounds Z).mpr (thermal_le_same w am_refl))
  exact ro_strict w (thermal_strict_weak w cz ((bounds c).mp less)) am_refl

#print axioms thermal_cut_finite
#print axioms thermal_cut_exclude
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

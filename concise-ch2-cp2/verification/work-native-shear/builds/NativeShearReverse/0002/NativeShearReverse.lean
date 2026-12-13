import NativeShearCollapse

/-! Reverse the first input by a half turn. Return the origin for a
zero reading. Otherwise ask which axial point the reading scales
to the unit. These tests use only the incidence and the given table. -/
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


def ReverseValue (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) (x y z : X) :=
  ∃ w t, HalfTurn Q x w ∧ K w y t ∧
    ((Origin Q t ∧ Origin Q z) ∨ ProjectiveScale Q e t z e ∧ Radial Q e z)

theorem reverse_at (p : Spine Q e f o) :
    ((Origin Q t ∧ Origin Q z) ∨ ProjectiveScale Q e t z e ∧ Radial Q e z) ↔
      NativeIncidencePlane.Reciprocal Q e f t z := by
  refine or_congr Iff.rfl ⟨fun g => scaled_value p g.2 g.1,?_⟩
  intro inv
  obtain ⟨rt,rz⟩ := product_axes inv
  exact ⟨(p.incidence.projective_scale p.moves _ _ _).mpr
    ⟨rt,_,_,_,_,p.row_zero rz,inv,p.times_zero_right rt,p.row_zero (.inl rfl)⟩,rz⟩

theorem reverse_volume (p : Spine Q e f o) (k : Agree K (Volume Q e f)) :
    Agree (ReverseValue Q e K) (SignedVolume Q e f false) := by
  intro x y z
  constructor
  · rintro ⟨w,t,hw,kt,g⟩
    exact ⟨o,p.origin,w,(p.incidence.intrinsic_sum p.moves _ _ _).mpr ((half_iff p x w).mp hw),
      t,(k w y t).mp kt,(reverse_at p).mp g⟩
  rintro ⟨_,ho,w,hw,t,kt,g⟩
  obtain rfl := p.pin ho
  exact ⟨w,t,(half_iff p x w).mpr ((p.incidence.intrinsic_sum p.moves _ _ _).mp hw),
    (k w y t).mpr kt,(reverse_at p).mpr g⟩

theorem reverse_value (s : Start Q e f o) (k : Agree K (Recorded Q e f)) :
    Agree (ReverseValue Q e K) (Dual Q e false) := by
  have p := s.1.spine
  have a := (recorded_table s).anchor
  have c : Abelian Q e f := (commute_abelian p).mp s.2.1
  have r := reverse_volume (K:=K) p (fun x y z => (k x y z).trans (recorded_volume s x y z))
  exact fun x y z => (r x y z).trans ((signed_equations p a c false).2 x y z)

theorem reverse_closure (s : Start Q e f o) :
    Polar.Closure (Recorded Q e f) (ReverseValue Q e (Recorded Q e f)) e f o :=
  Polar.closure_iff.mpr (Polar.regenerate s.1.spine (recorded_table s).anchor
    ((commute_abelian s.1.spine).mp s.2.1) (recorded_dual s)
    (reverse_value s (fun _ _ _ => Iff.rfl)))

#print axioms ReverseValue
#print axioms reverse_at
#print axioms reverse_volume
#print axioms reverse_value
#print axioms reverse_closure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

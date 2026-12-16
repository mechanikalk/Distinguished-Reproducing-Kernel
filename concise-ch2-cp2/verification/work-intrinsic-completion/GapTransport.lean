import GapContact

/- Equivalent incidence relations have the same operations, adjoints
   and comparison of represented norms. This does not require extensional
   equality of predicates. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w b c r t : X}
variable {D M N H : X → X → Prop}

variable {P : X → X → Prop}
variable (d : DualTests Q e f o) (a : Equivalent Q P)
include d a

theorem gap_times (x y z : X) : Times Q e f x y z ↔ Times P e f x y z := by
  have p := d.1.geometry.spine
  have q := (move_tests d a).1.geometry.spine
  exact (p.incidence.projective_times p.moves x y z).symm.trans
    ((a.times e x y z).trans (q.incidence.projective_times q.moves x y z))

theorem gap_plus (x y z : X) : Plus Q e f x y z ↔ Plus P e f x y z := by
  have p := d.1.geometry.spine
  have q := (move_tests d a).1.geometry.spine
  exact (p.incidence.projective_plus p.moves x y z).symm.trans
    ((a.plus e x y z).trans (q.incidence.projective_plus q.moves x y z))

theorem gap_adjoint (x y : X) : Adjoint Q e f x y ↔ Adjoint P e f x y := by
  have p := d.1.geometry.spine
  have q := (move_tests d a).1.geometry.spine
  have rx := a.radial e x
  have ry := a.radial e y
  constructor
  · intro h
    apply (adjoint_iff q (rx.mp h.radial) (ry.mp h.1)).mpr
    exact fun t v m => (a y t).symm.trans ((h.at_unit p ((gap_times d a _ _ _).mpr m)).trans (a e v))
  intro h
  apply (adjoint_iff p (rx.mpr h.radial) (ry.mpr h.1)).mpr
  exact fun t v m => (a y t).trans ((h.at_unit q ((gap_times d a _ _ _).mp m)).trans (a e v).symm)

theorem gap_sign (x : X) : NormSign Q e f x ↔ NormSign P e f x := by
  have sq (u : X) : SquareValue Q e f u ↔ SquareValue P e f u :=
    exists_congr fun _ => exists_congr fun _ => and_congr (gap_adjoint d a _ _) (gap_times d a _ _ _)
  exact or_congr (sq x) (exists_congr fun y => and_congr
    (exists_congr fun z => and_congr (a.origin z) (gap_plus d a x y z)) (sq y))

theorem gap_twin (t : TwinRepresentative Q e f) : TwinRepresentative P e f := by
  have grid (b c x : X) : Grid Q e f b c x ↔ Grid P e f b c x :=
    and_congr (a.radial e b) (and_congr (a.radial e c) (and_congr (a.same e b x)
      (exists_congr fun u => exists_congr fun v => and_congr
        (and_congr (a.same e e u) (a.same f f u))
        (and_congr (a.radial u v) (and_congr (a.same e c v) (a.same f x v))))))
  obtain ⟨g,inj,onto,h,twin⟩ := t
  refine ⟨g,inj,onto,h,?_⟩
  intro x
  obtain ⟨_,_,_,_,u,v,h,k⟩ := twin x
  exact ⟨_,_,_,_,(grid _ _ _).mp u,(grid _ _ _).mp v,
    (gap_adjoint d a _ _).mp h,(gap_adjoint d a _ _).mp k⟩

#print axioms gap_times
#print axioms gap_plus
#print axioms gap_adjoint
#print axioms gap_sign
#print axioms gap_twin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

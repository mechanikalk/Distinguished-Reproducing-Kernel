import FrameBridgeCalculate

/-! Carry all seven operation graphs across the two carriers using the original exponent recursion.
    Cross-type version of NativeStateSymmetryOperations. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.FrameBridge
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial)

variable {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop}
variable {e f o x y z : X} {g i j u v w : Y}

variable (p : Spine Q e f o) (s : Spine P g i j) (d : Bridge Q P D) (m : D e g)
include p s d m

theorem xfer_minus :
    ∀ {x y z u v w}, D x u → D y v → D z w →
      (Projective.minus Q e x y z ↔ Projective.minus P g u v w) :=
  fun dx dy dz => xfer_plus p s d m dy dz dx

theorem xfer_inverse (dx : D x u) (dy : D y v) :
    Projective.inverse Q e x y ↔ Projective.inverse P g u v :=
  xfer_times p s d m dx dy m

theorem xfer_push_exponent (dx : D x u) (dy : D y v) (dz : D z w)
    (h : Projective.exponent Q e x y z) : Projective.exponent P g u v w := by
  refine ⟨(xfer_radial p s d m dx).mp h.1,?_⟩
  intro R init next
  refine h.2 (fun a b => ∀ c l, D a c → D b l → R c l) ?_ ?_ v w dy dz
  · intro a ha c l da dl
    have eq : l=g := s.axis (.inl rfl) (d.same_row dl m)
    exact eq.symm ▸ init c ((d.origin da).mp ha)
  · intro a b r t prev inc mul c l db dt
    obtain ⟨k,da⟩ := d.left a
    obtain ⟨q,dr⟩ := d.left r
    exact next k c q l (prev k q da dr) ((xfer_plus p s d m da m db).mp inc)
      ((xfer_times p s d m dr dx dt).mp mul)

theorem xfer_exponent :
    ∀ {x y z u v w}, D x u → D y v → D z w →
      (Projective.exponent Q e x y z ↔ Projective.exponent P g u v w) :=
  fun dx dy dz => ⟨xfer_push_exponent p s d m dx dy dz,xfer_push_exponent s p d.flip m dx dy dz⟩

theorem xfer_bit (dx : D x u) : Projective.bit Q e x ↔ Projective.bit P g u :=
  xfer_times p s d m dx dx dx

theorem xfer_both :
    ∀ {x y z u v w}, D x u → D y v → D z w →
      (Projective.both Q e x y z ↔ Projective.both P g u v w) :=
  fun dx dy dz => and_congr (xfer_bit p s d m dx)
    (and_congr (xfer_bit p s d m dy) (xfer_times p s d m dx dy dz))

theorem xfer_either :
    ∀ {x y z u v w}, D x u → D y v → D z w →
      (Projective.either Q e x y z ↔ Projective.either P g u v w) := by
  intro _ _ _ _ _ _ dx dy dz
  refine and_congr (xfer_bit p s d m dx) (and_congr (xfer_bit p s d m dy) ⟨?_,?_⟩)
  · rintro ⟨a,b,add,mul,sub⟩
    obtain ⟨_,da⟩ := d.left a
    obtain ⟨_,db⟩ := d.left b
    exact ⟨_,_,(xfer_plus p s d m dx dy da).mp add,(xfer_times p s d m dx dy db).mp mul,
      (xfer_minus p s d m da db dz).mp sub⟩
  · rintro ⟨a,b,add,mul,sub⟩
    obtain ⟨_,da⟩ := d.right a
    obtain ⟨_,db⟩ := d.right b
    exact ⟨_,_,(xfer_plus p s d m dx dy da).mpr add,(xfer_times p s d m dx dy db).mpr mul,
      (xfer_minus p s d m da db dz).mpr sub⟩

#print axioms xfer_minus
#print axioms xfer_inverse
#print axioms xfer_push_exponent
#print axioms xfer_exponent
#print axioms xfer_bit
#print axioms xfer_both
#print axioms xfer_either
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.FrameBridge

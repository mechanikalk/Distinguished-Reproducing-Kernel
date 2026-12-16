import NativeStateSymmetryCalculate

/-! Transport the seven operation graphs along any incidence bridge
carrying the unit. For powers, test every possible image of the exponent
and accumulator throughout the iteration. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q P D : X → X → Prop}
variable {e f o g i j x y z u v w : X}

def OperationsAlong (D Q P : X → X → Prop) (e g : X) :=
  Carries D (Projective.plus Q e) (Projective.plus P g) ∧
  Carries D (Projective.minus Q e) (Projective.minus P g) ∧
  Carries D (Projective.times Q e) (Projective.times P g) ∧
  Carries D (Projective.exponent Q e) (Projective.exponent P g) ∧
  Carries D (Projective.both Q e) (Projective.both P g) ∧
  Carries D (Projective.either Q e) (Projective.either P g) ∧
  ∀ {x y u v}, D x u → D y v → (Projective.inverse Q e x y ↔ Projective.inverse P g u v)

variable (p : Spine Q e f o) (s : Spine P g i j) (d : Bridge Q P D) (m : D e g)
include p s d m

theorem carry_minus : Carries D (Projective.minus Q e) (Projective.minus P g) :=
  fun dx dy dz => carry_plus p s d m dy dz dx

theorem carry_inverse (dx : D x u) (dy : D y v) :
    Projective.inverse Q e x y ↔ Projective.inverse P g u v :=
  carry_times p s d m dx dy m

theorem push_exponent (dx : D x u) (dy : D y v) (dz : D z w)
    (h : Projective.exponent Q e x y z) : Projective.exponent P g u v w := by
  refine ⟨(carry_radial p s d m dx).mp h.1,?_⟩
  intro R init next
  refine h.2 (fun a b => ∀ c l, D a c → D b l → R c l) ?_ ?_ v w dy dz
  · intro a ha c l da dl
    have eq : l=g := s.axis (.inl rfl) (d.same_row dl m)
    exact eq.symm ▸ init c ((d.origin da).mp ha)
  · intro a b r t prev inc mul c l db dt
    obtain ⟨k,da⟩ := d.left a
    obtain ⟨q,dr⟩ := d.left r
    exact next k c q l (prev k q da dr) ((carry_plus p s d m da m db).mp inc)
      ((carry_times p s d m dr dx dt).mp mul)

theorem carry_exponent : Carries D (Projective.exponent Q e) (Projective.exponent P g) :=
  fun dx dy dz => ⟨push_exponent p s d m dx dy dz,push_exponent s p d.flip m dx dy dz⟩

theorem carry_bit (dx : D x u) : Projective.bit Q e x ↔ Projective.bit P g u :=
  carry_times p s d m dx dx dx

theorem carry_both : Carries D (Projective.both Q e) (Projective.both P g) :=
  fun dx dy dz => and_congr (carry_bit p s d m dx)
    (and_congr (carry_bit p s d m dy) (carry_times p s d m dx dy dz))

theorem carry_either : Carries D (Projective.either Q e) (Projective.either P g) := by
  intro _ _ _ _ _ _ dx dy dz
  refine and_congr (carry_bit p s d m dx) (and_congr (carry_bit p s d m dy) ⟨?_,?_⟩)
  · rintro ⟨a,b,add,mul,sub⟩
    obtain ⟨_,da⟩ := d.left a
    obtain ⟨_,db⟩ := d.left b
    exact ⟨_,_,(carry_plus p s d m dx dy da).mp add,(carry_times p s d m dx dy db).mp mul,
      (carry_minus p s d m da db dz).mp sub⟩
  · rintro ⟨a,b,add,mul,sub⟩
    obtain ⟨_,da⟩ := d.right a
    obtain ⟨_,db⟩ := d.right b
    exact ⟨_,_,(carry_plus p s d m dx dy da).mpr add,(carry_times p s d m dx dy db).mpr mul,
      (carry_minus p s d m da db dz).mpr sub⟩

theorem carry_operations : OperationsAlong D Q P e g :=
  ⟨carry_plus p s d m,carry_minus p s d m,carry_times p s d m,carry_exponent p s d m,
    carry_both p s d m,carry_either p s d m,carry_inverse p s d m⟩

#print axioms OperationsAlong
#print axioms carry_minus
#print axioms carry_inverse
#print axioms push_exponent
#print axioms carry_exponent
#print axioms carry_bit
#print axioms carry_both
#print axioms carry_either
#print axioms carry_operations
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

import NativeDiagramInvariance

/-! Transport the arithmetic, pairing and kernel graphs by moving each
witness along the incidence bijection. This does not require a chart. -/
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidenceDiagram.Relabel
open NativeIncidencePlane (Times Difference Inverse Conjugate AddPoint Pairing Power
  Reciprocal KernelGraph)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop} (r : Relabel Q R)
include r

private theorem exists_image {A : X → Prop} {B : Y → Prop}
    (h : ∀ x, A x ↔ B (r.send x)) : (∃ x, A x) ↔ (∃ y, B y) := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨r.send x,(h x).mp hx⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := r.onto y
    exact ⟨x,(h x).mpr hy⟩

theorem times (e f a b c : X) :
    Times Q e f a b c ↔ Times R (r.send e) (r.send f) (r.send a) (r.send b) (r.send c) := by
  apply r.exists_image
  intro z
  apply r.exists_image
  exact fun w => and_congr (r.grid e f a c z) (and_congr (r.grid e f e b w) (r.radial w z))

theorem difference (e f a b c : X) :
    Difference Q e f a b c ↔ Difference R (r.send e) (r.send f) (r.send a) (r.send b) (r.send c) :=
  r.plus e f b c a

theorem inverse (e f a b : X) :
    Inverse Q e f a b ↔ Inverse R (r.send e) (r.send f) (r.send a) (r.send b) :=
  r.times e f a b e

theorem conjugate (e f a b : X) :
    Conjugate Q e f a b ↔ Conjugate R (r.send e) (r.send f) (r.send a) (r.send b) := by
  refine and_congr (r.radial e a) (and_congr (r.radial e b) ?_)
  have test (w : X) :
      (∃ c, Times Q e f w b c ∧ NativeIncidencePlane.Opposite Q e f e c) ↔
      (∃ c, Times R (r.send e) (r.send f) (r.send w) (r.send b) c ∧
        NativeIncidencePlane.Opposite R (r.send e) (r.send f) (r.send e) c) := by
    apply r.exists_image
    exact fun c => and_congr (r.times e f w b c) (r.opposite e f e c)
  constructor
  · intro h y
    obtain ⟨w,rfl⟩ := r.onto y
    exact fun hw => (r.respects w a).symm.trans
      ((h w ((r.radial e w).mpr hw)).trans (test w))
  · exact fun h w hw => (r.respects w a).trans
      ((h (r.send w) ((r.radial e w).mp hw)).trans (test w).symm)

theorem pairing (e f x y z : X) :
    Pairing Q e f x y z ↔ Pairing R (r.send e) (r.send f) (r.send x) (r.send y) (r.send z) := by
  iterate 8
    apply r.exists_image
    intro
  rename_i a b c d u v p t
  exact and_congr (r.grid e f a b x) (and_congr (r.grid e f c d y)
    (and_congr (r.conjugate e f c u) (and_congr (r.conjugate e f d v)
    (and_congr (r.times e f a u p) (and_congr (r.times e f b v t) (r.plus e f p t z))))))

theorem addition (e f x y z : X) :
    AddPoint Q e f x y z ↔ AddPoint R (r.send e) (r.send f) (r.send x) (r.send y) (r.send z) := by
  iterate 6
    apply r.exists_image
    intro
  rename_i a b c d u v
  exact and_congr (r.grid e f a b x) (and_congr (r.grid e f c d y)
    (and_congr (r.plus e f a c u) (and_congr (r.plus e f b d v) (r.grid e f u v z))))

theorem power (e f a : X) (n : Nat) (z : X) :
    Power Q e f a n z ↔ Power R (r.send e) (r.send f) (r.send a) n (r.send z) := by
  induction n generalizing z with
  | zero => exact and_congr (r.radial e a) ⟨congrArg r.send,r.inj⟩
  | succ n ih =>
    apply r.exists_image
    exact fun w => and_congr (ih w) (r.times e f w a z)

theorem reciprocal (e f a z : X) :
    Reciprocal Q e f a z ↔ Reciprocal R (r.send e) (r.send f) (r.send a) (r.send z) :=
  or_congr (and_congr (r.origin a) (r.origin z)) (r.inverse e f a z)

theorem kernel (e f : X) (sign : Bool) (x y z : X) :
    KernelGraph Q e f sign x y z ↔
      KernelGraph R (r.send e) (r.send f) sign (r.send x) (r.send y) (r.send z) := by
  apply r.exists_image
  intro p
  apply r.exists_image
  intro w
  refine and_congr (r.pairing e f x y p) ?_
  cases sign
  · refine and_congr (r.difference e f e p w) ?_
    apply r.exists_image
    exact fun d => and_congr (r.power e f w 3 d) (r.reciprocal e f d z)
  · exact and_congr (r.plus e f e p w) (r.power e f w 3 z)

#print axioms exists_image
#print axioms times
#print axioms difference
#print axioms inverse
#print axioms conjugate
#print axioms pairing
#print axioms addition
#print axioms power
#print axioms reciprocal
#print axioms kernel
end Concise.NativeIncidenceDiagram.Relabel

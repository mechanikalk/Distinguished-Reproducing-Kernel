import BPEscape

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}


variable {W : X}

/-- The trace product and the third point both follow from incidence.
    When the abscissas agree, the second reading is first contact. -/
def BPLaws (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i p n c k : X) : Prop :=
  (∀ x, ZRational Q e o x → ∃ t, BPTrace Q e o K L i p x t ∧
    ∀ T, BPTrace Q e o K L i p x T →
      SameRow Q T t ∧ ZRational Q e o T ∧ ro_positive Q e o T) ∧
  (∀ x y, ZRational Q e o x → ZRational Q e o y → FibrePoint Q e o c x y →
    ((∃ m, BPContact Q e o m x y) ↔ ¬ SameRow Q y o) ∧
    (BPDouble Q e o n c x y ↔ ¬ SameRow Q y o) ∧
    (¬ SameRow Q y o → BPPartner Q e o n c k x y) ∧
    (∀ r t, IntrinsicSum Q x n r → BPTrace Q e o K L i p x t →
      (BPSquare Q e o t ↔ ¬ SameRow Q r o ∧ BPSquare Q e o r)) ∧
    (∀ u v, ZRational Q e o u → ZRational Q e o v → FibrePoint Q e o c u v →
      ¬ SameRow Q x u → BPSecant Q e o n c x y u v) ∧
    (¬ SameRow Q y o → ∃ m d z, BPContact Q e o m x y ∧ BPLineAt Q e o n m d x y ∧
      BPThird Q e o n c m d x x z ∧ BPFromContact Q e o c z ∧
      ∀ U V p' q', ¬ SameRow Q U x → BPContact Q e o p' x y →
        BPLineAt Q e o n p' q' x y → BPLineAt Q e o n p' q' U V →
        FibrePoint Q e o c U V → SameRow Q U z)) ∧
  (∀ z, BPFromContact Q e o c z → ZRational Q e o z ∧
    (∃ v, ZRational Q e o v ∧ FibrePoint Q e o c z v) ∧
    ∀ t, BPTrace Q e o K L i p z t → BPSquare Q e o t) ∧
  ∀ x U y V m d, ZRational Q e o x → ZRational Q e o U → FibrePoint Q e o c x U →
    ZRational Q e o y → ZRational Q e o V → FibrePoint Q e o c y V →
    ZRational Q e o m → ZRational Q e o d →
    BPLineAt Q e o n m d x U → BPLineAt Q e o n m d y V →
    (¬ SameRow Q x y ∨ BPContact Q e o m x U) →
    ∃ z, ZRational Q e o z ∧ BPThird Q e o n c m d x y z ∧
      ∀ A B C h u, BPTrace Q e o K L i p x A → BPTrace Q e o K L i p y B →
        BPTrace Q e o K L i p z C → am_mul Q e o A B h → am_mul Q e o h C u →
        BPSquare Q e o u

theorem bp_laws (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (Wn : IntrinsicSum Q W n o) :
    BPLaws Q e o K L i p n c k := by
  refine ⟨fun _ => bp_read w kc lc hi hp pn two en,?_,
    fun _ => bp_obstruction w kc lc hi hp pn two en curve nn qj,?_⟩
  · intro x y rx ry pt
    obtain ⟨first,second⟩ := bp_double w kc lc hi hp pn two en curve rx ry pt
    exact ⟨first,second,bp_partner w kc lc hi hp pn two en curve nn qj Wn rx ry pt,
      fun _ _ => bp_filter w kc lc hi hp pn two en curve nn qj rx ry pt,
      fun _ _ => bp_secant w kc lc hi hp pn two en curve rx ry pt,
      bp_attain w kc lc hi hp pn two en curve rx ry pt⟩
  intro x U y V m d rx rU pt ry rV other rm rd line second test
  obtain ⟨z,rz,third⟩ := bp_meet w kc lc hi hp pn two en curve rm rd rx ry line pt ⟨V,second,other⟩ test
  exact ⟨z,rz,third,fun _ _ _ _ _ => bp_triple w kc lc hi hp pn two en curve nn qj
    rx rU pt ry rV other rd line second test rz third⟩

#print axioms BPLaws
#print axioms bp_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

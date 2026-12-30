import BYTurn
import BYCounts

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


variable {g h A B C D' E F G H J N R S T U V W Y Z : X}

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- Both readings of one member of the family. The normalized
    abscissa and scale refer to the same offset used in the scan. -/
def BYFamily (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i p n q k d c u : X) : Prop :=
  ¬ FibreSingular Q e o c ∧ ZRational Q e o u ∧ ¬ SameRow Q u o ∧
  am_mul Q e o u n d ∧ (∀ h, am_mul Q e o h n d → SameRow Q u h) ∧
  BYCounts Q e o i n q d c ∧
  (∀ a b, ZRational Q e o a → IntrinsicSum Q a d b →
    ∃ x r, ZRational Q e o x ∧ am_mul Q e o u x a ∧ IntrinsicSum Q x n r ∧
      am_mul Q e o u r b ∧ (∀ y, am_mul Q e o u y a → SameRow Q x y) ∧
      ∀ U m, BYChord Q e o n c u x U r m ↔
        BJPoint Q e o c a U ∧ ¬ SameRow Q b o ∧ am_mul Q e o m b U) ∧
  (∀ x a r T, ZRational Q e o x → am_mul Q e o u x a → IntrinsicSum Q x n r →
    BPTrace Q e o K L i p x T →
      ∃ l h b, hs_cube Q e o u l ∧ am_mul Q e o r T h ∧ am_mul Q e o l h b ∧
        (∀ y, FibrePoint Q e o c a y ↔ am_mul Q e o y y b)) ∧
  (∀ x U r m, BYChord Q e o n c u x U r m →
    ∃ y V t R v, BYChord Q e o n c u y V t m ∧ ¬ SameRow Q x y ∧
      am_mul Q e o r t k ∧ am_mul Q e o m m R ∧ am_mul Q e o u v R ∧
      ∀ C, HVSequence Q e o i p C → ∀ s a b, Aligned Q e s →
        Aligned Q e a → ¬ SameRow Q a o → Aligned Q e b → ¬ SameRow Q b o →
        (BMFit Q e o C s a b x y r t v ↔ BSDOrderOne Q o C s)) ∧
  ∀ C, HVSequence Q e o i p C → ∀ x U y V r t m R s a b v,
    BYChord Q e o n c u x U r m → BYChord Q e o n c u y V t m → ¬ SameRow Q x y →
    am_mul Q e o m m R → Aligned Q e s →
    Aligned Q e a → ¬ SameRow Q a o → Aligned Q e b → ¬ SameRow Q b o →
    (BMFit Q e o C s a b x y r t v ↔ BSDOrderOne Q o C s ∧ am_mul Q e o u v R)

theorem by_family (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (prime : CountPrime Q e o n) (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (cube : hs_cube Q e o d c)
    (un : am_mul Q e o u n d) : BYFamily Q e o K L i p n q k d c u := by
  have rn := cd_axis w prime.1
  have nu : ¬ SameRow Q u o := fun uo => nd ((am_zero w un).mpr (.inl uo))
  have hu := bp_div w (zr_whole w (.inl prime.1)) (zr_whole w (.inl hd))
    prime.2.1 (aq_comm w un rn)
  have smooth : ¬ FibreSingular Q e o c :=
    fun bad => nd ((hs_cube_zero w cube).mp ((fibre_singular w).mp bad))
  exact ⟨smooth,hu,nu,un,fun _ hn =>
      (am_cancel w prime.2.1 (aq_comm w un rn) (aq_comm w hn rn)).mpr am_refl,
    by_counts w hi prime two en nn hd cube,fun _ _ => by_coord w hu nu un,
    fun _ _ _ _ => by_scale w kc lc hi hp pn two en cube hu un,
    fun _ _ _ _ => by_turn w kc lc hi hp pn two en nn qj cube hu nu un,
    fun _ seq _ _ _ _ _ _ _ _ _ _ _ _ => by_fit w kc lc hi hp pn two en seq cube hu nu un⟩

#print axioms BYFamily
#print axioms by_family
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

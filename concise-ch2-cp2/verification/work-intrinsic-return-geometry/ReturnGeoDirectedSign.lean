import ReturnGeoDirectedTransfer


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}


variable {J : X → X → Prop} {S : X → Prop}

variable {M N : X → X → Prop}

/-- The unit test uses incidence with an antipode. Nonunit columns
    are reversed, while unit columns stay fixed. -/
def ge_direct_sign (Q : X → X → Prop) (n : X → X) (x y : X) :=
  (Q x (n x) ∧ y=x) ∨ (¬ Q x (n x) ∧ y=n x)

variable {n : X → X}
variable (inv : ∀ x, n (n x)=x)
variable (pairSign : sc_pair Q (fun x y => y=n x) (fun x y => y=n x))

include inv pairSign in
theorem ge_direct_sign_map (sep : ∀ {a b}, SameRow Q a b → a=b)
    (dec : ∀ x, Q x (n x) ∨ ¬ Q x (n x)) :
    ge_direct_map Q (ge_direct_sign Q n) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    rcases dec x with hit|off
    · exact ⟨_,.inl ⟨hit,rfl⟩⟩
    exact ⟨_,.inr ⟨off,rfl⟩⟩
  · rintro x y (⟨hit,rfl⟩|⟨off,rfl⟩)
    · exact .inl ⟨hit,rfl⟩
    exact .inr ⟨fun h => off ((pairSign.2.2 rfl rfl).mpr h),(inv x).symm⟩
  · rintro x y z (⟨h,rfl⟩|⟨h,rfl⟩) (⟨k,rfl⟩|⟨k,rfl⟩)
    · rfl
    · exact (k h).elim
    · exact (h k).elim
    rfl
  rintro x y (⟨_,rfl⟩|⟨_,rfl⟩) k
  · exact Iff.rfl
  have al (t : X) : Aligned Q k t ↔ Radial Q k t := by
    constructor
    · rintro ⟨a,ra,row⟩
      exact sep row ▸ ra
    exact fun rt => ⟨t,rt,fun _ => Iff.rfl⟩
  exact (al _).symm.trans ((pairSign.1.2.2 rfl k).trans (al _))

include pairSign in
theorem ge_direct_commute (d : rb_turn Q D) (xy : D x y)
    (xu : ge_direct_sign Q n x u) (yv : ge_direct_sign Q n y v) :
    D u v := by
  obtain ⟨_,_,rfl,rfl,nn⟩ := d.2.2.2 _ _ pairSign x y xy
  have eq := d.2.2.1 xy nn
  rcases xu with ⟨h,rfl⟩|⟨h,rfl⟩ <;> rcases yv with ⟨k,rfl⟩|⟨k,rfl⟩
  · exact xy
  · exact (k (eq.mp h)).elim
  · exact (h (eq.mpr k)).elim
  exact nn

include pairSign in
theorem ge_direct_off (sym : ∀ x y, Q x y → Q y x)
    (xu : ge_direct_sign Q n x u) (q : sx_quiet Q e x) : sx_quiet Q e u := by
  rcases xu with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact q
  intro t rt hit
  obtain ⟨z,rz,xz⟩ := (rb_contact_move (e:=e) sym pairSign (show n x=n x from rfl)).mpr ⟨t,rt,hit⟩
  exact q z rz xz

include inv pairSign in
theorem ge_direct_apply (h : rb_constraints Q e o) (neq : e≠o)
    (sep : ∀ {a b}, SameRow Q a b → a=b) (dec : ∀ x, Q x (n x) ∨ ¬ Q x (n x))
    (unit : Q e (n e)) (off : ¬ Q f (n f)) (hit : Q e (n f)) (back : ¬ Q f e) :
    let R := ge_direct_twist Q (ge_direct_sign Q n)
    ge_direct_test R e o ∧ R e f ∧ ¬ R f e ∧
    ∃ A B : Nat → X → Prop, (∀ i, ∃ x t, A i x ∧ B i t) ∧
      (∀ i x y, A i x → A i y → x=y) ∧
      ∀ i j x t, A i x → B j t → (R x t ↔ i=j) := by
  have p := ge_direct_sign_map inv pairSign sep dec
  have ee : ge_direct_sign Q n e e := .inl ⟨unit,rfl⟩
  exact ⟨ge_direct_transport p sep ee (ge_direct_off pairSign h.1)
      (fun _ d => ge_direct_commute pairSign d) h,⟨_,.inr ⟨off,rfl⟩,hit⟩,
    fun bad => back ((ge_direct_read p ee).mp bad),ge_direct_match p h neq⟩

#print axioms ge_direct_sign
#print axioms ge_direct_sign_map
#print axioms ge_direct_commute
#print axioms ge_direct_off
#print axioms ge_direct_apply
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

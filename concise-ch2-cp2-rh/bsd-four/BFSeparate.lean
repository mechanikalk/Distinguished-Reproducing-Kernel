import BFTable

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


variable {g h A B C D' E F G H J R S T U V W Y Z : X}

/-- Neither of the two comparisons suffices alone. Agreement on
    both recovers the complete square-class comparison. -/
theorem bf_separate (w : rw_marked Q e o f M D P)
    (aa : am_mul Q e o a a s) (rs : ZRational Q e o s)
    (rn : ZRational Q e o n) (rw : ZRational Q e o W)
    (read : BSReading Q e o K L i p n q c W a)
    (rx : ZRational Q e o x) (rU : ZRational Q e o U) (pt : FibrePoint Q e o c x U)
    (ry : ZRational Q e o y) (rV : ZRational Q e o V) (other : FibrePoint Q e o c y V)
    (cover : BFCover Q e o a n c W x T) (one : BFTable Q e o a n c W x U T)
    (two : BFTable Q e o a n c W y V R) :
    BSAgree Q e o a x y ↔ (BPSquare Q e o T ↔ BPSquare Q e o R) ∧
      (BFEven Q e o n c W x U ↔ BFEven Q e o n c W y V) := by
  obtain ⟨na,points,eqv,_⟩ := read
  have re := zr_whole w (.inl (count_one w))
  have combine := fun {z} (rz : ZRational Q e o z) (xz : BSAgree Q e o a x z)
      (yz : BSAgree Q e o a y z) => eqv.2.2 x z y rx rz ry xz (eqv.2.1 y z ry rz yz)
  have move := fun {z} (rz : ZRational Q e o z) (same : BSAgree Q e o a x y)
      (xz : BSAgree Q e o a x z) => eqv.2.2 y x z ry rx rz (eqv.2.1 x y rx ry same) xz
  have neutral := fun (src : BPFromContact Q e o c x) =>
    bs_neutral w aa rs na points rx rU pt src ry rV other
  rcases cover with ⟨_,src|xn⟩|⟨_,xw|xe⟩
  · obtain ⟨B,A⟩ := one.1.mp src
    constructor
    · intro same
      obtain ⟨D,C⟩ := two.1.mp ((neutral src).mp same)
      exact ⟨⟨fun _ => D,fun _ => B⟩,⟨fun _ => C,fun _ => A⟩⟩
    exact fun h => (neutral src).mpr (two.1.mpr ⟨h.1.mp B,h.2.mp A⟩)
  · obtain ⟨B,A⟩ := one.2.1.mp xn
    constructor
    · intro same
      obtain ⟨D,C⟩ := two.2.1.mp (move rn same xn)
      exact ⟨⟨fun _ => D,fun _ => B⟩,⟨fun a => (A a).elim,fun c => (C c).elim⟩⟩
    exact fun h => combine rn xn (two.2.1.mpr ⟨h.1.mp B,fun c => A (h.2.mpr c)⟩)
  · obtain ⟨B,A⟩ := one.2.2.1.mp xw
    constructor
    · intro same
      obtain ⟨D,C⟩ := two.2.2.1.mp (move rw same xw)
      exact ⟨⟨fun b => (B b).elim,fun d => (D d).elim⟩,⟨fun _ => C,fun _ => A⟩⟩
    exact fun h => combine rw xw (two.2.2.1.mpr ⟨fun d => B (h.1.mpr d),h.2.mp A⟩)
  obtain ⟨B,A⟩ := one.2.2.2.mp xe
  constructor
  · intro same
    obtain ⟨D,C⟩ := two.2.2.2.mp (move re same xe)
    exact ⟨⟨fun b => (B b).elim,fun d => (D d).elim⟩,⟨fun a => (A a).elim,fun c => (C c).elim⟩⟩
  exact fun h => combine re xe (two.2.2.2.mpr ⟨fun d => B (h.1.mpr d),fun c => A (h.2.mpr c)⟩)

#print axioms bf_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

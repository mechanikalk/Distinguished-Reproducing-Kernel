import BFSeparate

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

/-- Rational witnesses for all four combinations. The first and
    second observations are made on the same point in each case. -/
def BFPatterns (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i p n q c W j : X) : Prop :=
  ∃ A B C x y T,
    BPTrace Q e o K L i p W A ∧ ¬ BPSquare Q e o A ∧ BFEven Q e o n c W W o ∧
    BPTrace Q e o K L i p e B ∧ ¬ BPSquare Q e o B ∧ ¬ BFEven Q e o n c W e q ∧
    BPTrace Q e o K L i p n C ∧ BPSquare Q e o C ∧ ¬ BFEven Q e o n c W n j ∧
    ZRational Q e o x ∧ ZRational Q e o y ∧ FibrePoint Q e o c x y ∧
    BPFromContact Q e o c x ∧ BPTrace Q e o K L i p x T ∧ BPSquare Q e o T ∧
    BFEven Q e o n c W x y

theorem bf_patterns (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q) (nn : am_mul Q e o n n j)
    (Wn : IntrinsicSum Q W n o) (Wpt : FibrePoint Q e o c W o)
    (ept : FibrePoint Q e o c e q) (npt : FibrePoint Q e o c n j)
    (rows : ∀ x y, ZRational Q e o x → ZRational Q e o y → FibrePoint Q e o c x y →
      ∃ T, BPTrace Q e o K L i p x T ∧ BFTable Q e o a n c W x y T)
    (source : ∃ x y, ZRational Q e o x ∧ ZRational Q e o y ∧
      FibrePoint Q e o c x y ∧ BPFromContact Q e o c x)
    (eqv : BSEquivalence Q e o a) : BFPatterns Q e o K L i p n q c W j := by
  have re := zr_whole w (.inl (count_one w))
  have rn := zr_add w re re two
  have rw := zr_neg w rn (an_swap w Wn)
  obtain ⟨A,wa,tW⟩ := rows W o rw (zr_whole w (.inl (rc_null am_refl))) Wpt
  obtain ⟨B,eb,te⟩ := rows e q re (zr_add w re rn en) ept
  obtain ⟨C,nc,tn⟩ := rows n j rn (zr_mul w rn rn nn) npt
  obtain ⟨x,y,rx,ry,pt,hit⟩ := source
  obtain ⟨T,xt,tx⟩ := rows x y rx ry pt
  obtain ⟨a1,a2⟩ := tW.2.2.1.mp (eqv.1 W W rw am_refl)
  obtain ⟨b1,b2⟩ := te.2.2.2.mp (eqv.1 e e re am_refl)
  obtain ⟨c1,c2⟩ := tn.2.1.mp (eqv.1 n n rn am_refl)
  exact ⟨A,B,C,x,y,T,wa,a1,a2,eb,b1,b2,nc,c1,c2,rx,ry,pt,hit,xt,tx.1.mp hit⟩

#print axioms BFPatterns
#print axioms bf_patterns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

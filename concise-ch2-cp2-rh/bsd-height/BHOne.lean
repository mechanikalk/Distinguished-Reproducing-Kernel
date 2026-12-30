import BHAll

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

/-- A statement just about points and lines. One point outside
    the unique blank ordinate suffices. Its own closure escapes
    every finite list and every single point misses a generator. -/
def BHOne (Q : X → X → Prop) (e o n j c W : X) : Prop :=
  BJPoint Q e o c W o ∧ BJPoint Q e o c n j ∧
  (∀ x U, BJPoint Q e o c x U → (SameRow Q U o ↔ SameRow Q x W)) ∧
  (∀ S, BHClosed Q e o n c S → S W o → S n j →
    ∀ x U, BJPoint Q e o c x U → S x U) ∧
  (∀ x U, BJPoint Q e o c x U →
    ∃ S, BHClosed Q e o n c S ∧ S x U ∧ (¬ S W o ∨ ¬ S n j)) ∧
  (¬ BHReach Q e o n j c W o) ∧
  ∀ (I : X → Prop) (H : (X → X → Prop) → X → Prop), IndexSum Q o I H →
    (∀ u, I u → ZRational Q e o u) →
    ∃ z Z, BJPoint Q e o c z Z ∧ BHReach Q e o n j c z Z ∧ ∀ u, I u → ¬ SameRow Q z u

theorem bh_one (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (Wn : IntrinsicSum Q W n o)
    (anchor : BJPoint Q e o c W o) (ept : BJPoint Q e o c e q) (npt : BJPoint Q e o c n j)
    (inf : BPInfinite Q e o K L i p n q c)
    (all : BFExact Q e o K L i p n q c W j k a)
    (trace : BJRule Q e o n c (fun x _ => BJTrace Q e o K L i p x))
    (even : BJRule Q e o n c (BFEven Q e o n c W))
    (reach : ∀ x U, BJPoint Q e o c x U → (BHReach Q e o n j c x U ↔ BJTrace Q e o K L i p x)) :
    BHOne Q e o n j c W := by
  refine ⟨anchor,npt,?_,?_,fun _ _ pt => bh_minimum all trace even anchor npt pt,?_,?_⟩
  · intro x U pt
    obtain ⟨r,xr⟩ := (an_group w).reversible.toProbeSum.total x n
    exact (bp_blank w curve pt.1 pt.2.2 xr).trans
      ⟨(an_group w).cancel (an_swap w xr) (an_swap w Wn),
        fun eq => (an_group w).single ((ag_rows w eq am_refl am_refl).mp xr) Wn⟩
  · intro S closed base start x U pt
    exact bh_all w kc lc hi hp pn two en curve nn qj Wn anchor ept npt all trace reach closed base start pt
  · obtain ⟨_,_,_,_,_,_,tr,bad,_⟩ := all.2.2.1
    exact fun h => bad ((bj_trace all anchor tr).mp ((reach W o anchor).mp h))
  intro I H idx rat
  obtain ⟨z,Z,T,_,rz,rZ,onZ,_,read,_,_,square,out⟩ := inf.2 I H idx rat
  have pt : BJPoint Q e o c z Z := ⟨rz,rZ,onZ⟩
  exact ⟨z,Z,pt,(reach z Z pt).mpr ⟨T,read,square⟩,fun u hu => (out u hu).1⟩

#print axioms BHOne
#print axioms bh_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import BGUnique
import BGVertical
import BJLaws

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

/-- One and only one end of the chord has a square trace. This
    follows from the line rule at the rejected anchor. -/
theorem bg_select (all : BFExact Q e o K L i p n q c W j k a)
    (anchor : BJPoint Q e o c W o)
    (law : BJRule Q e o n c (fun x _ => BJTrace Q e o K L i p x))
    (pair : BGPair Q e o n c W k x U y V r t m R) :
    (BJTrace Q e o K L i p x ∧ ¬ BJTrace Q e o K L i p y) ∨
    (BJTrace Q e o K L i p y ∧ ¬ BJTrace Q e o K L i p x) := by
  obtain ⟨pt,other,_,_,_,_,_,_,_,_,_,_,left,_⟩ := pair
  obtain ⟨_,_,_,_,_,_,tr,bad,_⟩ := all.2.2.1
  have no := fun h => bad ((bj_trace all anchor tr).mp h)
  have out := law W o x U y V anchor pt other left
  rcases (bj_bits all pt).1 with yes|neg
  · exact .inl ⟨yes,fun hit => no ((out.mp hit).mpr yes)⟩
  exact .inr ⟨out.mpr ⟨fun h => (no h).elim,fun h => (neg h).elim⟩,neg⟩

theorem bg_filter (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (pt : BJPoint Q e o c x U) (xr : IntrinsicSum Q x n r) (nr : ¬ SameRow Q r o) :
    BJTrace Q e o K L i p x ↔ BPSquare Q e o r := by
  have test := fun {T} (tr : BPTrace Q e o K L i p x T) =>
    bp_filter w kc lc hi hp pn two en curve nn qj pt.1 pt.2.1 pt.2.2 xr tr
  constructor
  · rintro ⟨_,tr,sq⟩
    exact ((test tr).mp sq).2
  intro sq
  obtain ⟨T,tr,_⟩ := bp_read w kc lc hi hp pn two en pt.1
  exact ⟨T,tr,(test tr).mpr ⟨nr,sq⟩⟩

/-- Membership in the square side depends only on the abscissa row. -/
theorem bg_trace_move (w : rw_marked Q e o f M D P)
    (tr : BJTrace Q e o K L i p x) (same : SameRow Q x y) :
    BJTrace Q e o K L i p y := by
  obtain ⟨T,⟨a,ea,read⟩,sq⟩ := tr
  exact ⟨T,⟨a,(ag_rows w am_refl am_refl same).mp ea,read⟩,sq⟩

#print axioms bg_select
#print axioms bg_filter
#print axioms bg_trace_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

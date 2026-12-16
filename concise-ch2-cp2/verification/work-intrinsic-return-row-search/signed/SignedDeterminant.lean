import SignedPacket

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}
variable {I J : Type} {Y Z' : I → X × X}

/-- Expand a row from left to right. At column j, delete it and use
    r + tail = entry * minor for the alternating sign. -/
def hs_expand (Q : X → X → Prop) (e o : X) (row : J → X)
    (minor : List J → X → Prop) (cols : List J) : List J → X → Prop :=
  List.rec (motive := fun _ => List J → X → Prop) (fun _ r => SameRow Q r o)
    (fun j js rest before r => ∃ u v t, minor (before ++ js) u ∧
      am_mul Q e o (row j) u v ∧ rest (before ++ [j]) t ∧ IntrinsicSum Q r t v) cols

/-- Laplace determinant in the specified index order. The empty determinant
    is the recovered unit. Both outer lists start at the same order. -/
def hs_det (Q : X → X → Prop) (e o : X) (entry : J → J → X)
    (rows : List J) : List J → X → Prop :=
  List.rec (motive := fun _ => List J → X → Prop) (fun _ r => SameRow Q r e)
    (fun i _ minor cols => hs_expand Q e o (entry i) minor cols []) rows

theorem hs_expand_value (w : rw_marked Q e o f M D P) {row : J → X}
    (hr : ∀ j, Aligned Q e (row j)) {minor : List J → X → Prop}
    (hm : ∀ cs, ∃ u, minor cs u ∧ Aligned Q e u ∧ ∀ v, minor cs v → SameRow Q u v)
    (cols before : List J) :
    ∃ r, hs_expand Q e o row minor cols before r ∧ Aligned Q e r ∧
      ∀ s, hs_expand Q e o row minor cols before s → SameRow Q r s := by
  induction cols generalizing before with
  | nil => exact ⟨o,am_refl,am_null w,fun _ h => am_rev h⟩
  | cons j js ih =>
    obtain ⟨u,mu,ru,unique⟩ := hm (before ++ js)
    obtain ⟨v,mul,_⟩ := am_total w (hr j) u
    obtain ⟨t,ht,rt,tail⟩ := ih (before ++ [j])
    obtain ⟨r,tr⟩ := (an_group w).reversible.onto t v
    have rr := az_diff_axis w rt (am_closed w mul ru) tr
    refine ⟨r,⟨u,v,t,mu,mul,ht,an_swap w tr⟩,rr,?_⟩
    rintro s ⟨u',_,t',mu',mul',ht',st⟩
    have eq := am_congr w mul mul' am_refl (unique u' mu')
    exact (an_group w).cancel ((ag_rows w (tail t' ht') am_refl am_refl).mp tr)
      (an_swap w st) eq

theorem hs_det_value (w : rw_marked Q e o f M D P) {entry : J → J → X}
    (h : ∀ i j, Aligned Q e (entry i j)) (rows cols : List J) :
    ∃ r, hs_det Q e o entry rows cols r ∧ Aligned Q e r ∧
      ∀ s, hs_det Q e o entry rows cols s → SameRow Q r s := by
  induction rows generalizing cols with
  | nil => exact ⟨e,am_refl,am_unit,fun _ a' => am_rev a'⟩
  | cons i is' ih =>
    exact hs_expand_value w (h i) (minor := hs_det Q e o entry is') ih cols []

theorem hs_det_reversal (w : rw_marked Q e o f M D P)
    (law : hs_reversal Q e o sign R) (move : ∀ i, R (Y i) (Z' i))
    (entry : (I → X) → (I → I → X) → J → J → X) (order : List J) (r : X) :
    (∃ diag prod, hs_packet Q e o sign Y diag prod ∧
      hs_det Q e o (entry diag prod) order order r) ↔
    (∃ diag prod, hs_packet Q e o sign Z' diag prod ∧
      hs_det Q e o (entry diag prod) order order r) := by
  constructor
  · rintro ⟨d',p',h,eq⟩
    exact ⟨d',p',(hs_packet_iff w law move d' p').mp h,eq⟩
  rintro ⟨d',p',h,eq⟩
  exact ⟨d',p',(hs_packet_iff w law move d' p').mpr h,eq⟩

#print axioms hs_expand
#print axioms hs_det
#print axioms hs_expand_value
#print axioms hs_det_value
#print axioms hs_det_reversal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

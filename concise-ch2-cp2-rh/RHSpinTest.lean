import RHLiftCriterion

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

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Compare x,u at the marks s,t. A normalized comparison uses a
    contact p of s and a contact q of t with q silent on p's direction.
    This is a predicate on two points. It has no motion parameter. -/
def TurnAt (Q : X → X → Prop) (s t x u : X) :=
  sx_quiet Q x u ∧
  (sx_quiet Q t u → sx_quiet Q s x) ∧
  ∀ p q, Q p s → Q q t → sx_quiet Q p q → Contact.Match Q u q p x

/-- Taking the marks themselves as the normalized pair gives
    the comparison at the marks. -/
theorem spin_reference (ss : Q s s) (tt : Q t t) (st : sx_quiet Q s t)
    (xu : TurnAt Q s t x u) : Contact.Match Q u t s x :=
  xu.2.2 s t ss tt st

/-- At the identity change of names the mark test is an ordinary
    equality of contact answers. -/
theorem spin_mark (sym : ∀ x y, Q x y → Q y x)
    (ss : Q s s) (tt : Q t t) (st : sx_quiet Q s t)
    (xu : TurnAt Q s t x u) : Q x s ↔ Q u t := by
  have m := spin_reference ss tt st xu Eq Eq (repeat_paired.mpr (sc_refl Q)) u s rfl rfl
  exact (Iff.intro (sym x s) (sym s x)).trans m.symm

/-- A paired change transports a silent comparison to a silent one,
    with the inverse partner on the second argument. -/
theorem spin_silent (sym : ∀ x y, Q x y → Q y x) (p : sc_pair Q H G)
    (yp : H y a) (bv : G b v) (silent : sx_quiet Q y v) : sx_quiet Q a b := by
  intro z az bz
  obtain ⟨w,wz⟩ := p.1.1 z
  have za := total_aligned_flip (rw_align az)
  have yw := (p.1.2.2 wz y).mp
    (total_aligned_flip ((p.1.2.2 yp z).mpr za))
  have wb := (p.2.2 wz bv).mp (sym _ _ bz)
  obtain ⟨i,yi,vi⟩ := rw_hit sym (rw_line.mpr yw) (sym _ _ wb)
  exact silent i yi vi

/-- If a paired change of y contacts the first mark, the two
    pointwise tests force the entire contact comparison of x,y. -/
theorem spin_edge (sym : ∀ x y, Q x y → Q y x)
    (ss : Q s s) (tt : Q t t) (st : sx_quiet Q s t)
    (xu : TurnAt Q s t x u) (yv : TurnAt Q s t y v)
    (hit : ∃ H G i, sc_pair Q H G ∧ H y i ∧ Q i s) : Q x y ↔ Q u v := by
  obtain ⟨H,G,p,h,yp,ps⟩ := hit
  obtain ⟨q,qv⟩ := h.2.1.2.1 v
  obtain ⟨b,bs⟩ := h.2.1.2.1 s
  have inv := repeat_paired.mpr (rb_shift_back (sc_swap sym h))
  have by' := sym _ _ ((h.2.2 yp bs).mpr ps)
  have qt := (spin_reference ss tt st yv _ _ inv q b qv bs).mpr by'
  have m := xu.2.2 p q ps qt (spin_silent sym h yp qv yv.1)
  obtain ⟨i,iu⟩ := h.1.2.1 u
  have read := m _ _ (repeat_paired.mpr (rb_shift_back h)) i y iu yp
  exact (Iff.intro (sym x y) (sym y x)).trans (read.symm.trans (h.2.2 iu qv))

#print axioms TurnAt
#print axioms spin_reference
#print axioms spin_mark
#print axioms spin_silent
#print axioms spin_edge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import BYFinite
import BYFit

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

/-- Compare reach from (0,1) on the unit cubic with a chord to
    (2,3). Its normalized abscissas are zero and four. -/
def BYExample (Q : X → X → Prop) (e o i p n q j u : X) : Prop :=
  BJPoint Q e o e o e ∧ BJPoint Q e o e n q ∧ ¬ SameRow Q n o ∧
  (∀ x U, BJPoint Q e o e x U →
    ((∀ S, BHClosed Q e o e e S → S o e → S x U) ↔ SameRow Q x o) ∧
    (SameRow Q x o → SameRow Q U e ∨ IntrinsicSum Q e U o)) ∧
  ∃ t, IntrinsicSum Q j n t ∧ BYChord Q e o n e u o e n e ∧
    BYChord Q e o n e u j q t e ∧
    ∀ C, HVSequence Q e o i p C →
      ∀ s a b, Aligned Q e s → Aligned Q e a → ¬ SameRow Q a o →
        Aligned Q e b → ¬ SameRow Q b o →
        (BMFit Q e o C s a b o j n t n ↔ BSDOrderOne Q o C s)

theorem by_example (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (hu : ZRational Q e o u)
    (nu : ¬ SameRow Q u o) (un : am_mul Q e o u n e) :
    BYExample Q e o i p n q j u := by
  obtain ⟨pt,other,closed,sign,live⟩ := by_finite w two en
  have grp := an_group w
  have ru := zr_axis w hu
  have on' := (grp.reversible.toProbeSum.zero (ra_origin w) n).1
  have uj := bhc_assoc w un nn am_one_left
  obtain ⟨t,jn⟩ := grp.reversible.toProbeSum.total j n
  obtain ⟨l,ul,_⟩ := am_total w ru t
  have ut := am_move w ul am_refl am_refl (grp.single (ag_distrib w jn uj un ul) (an_swap w en))
  have nq := roc_live w (rc_succ (count_one w) two) (an_swap w en)
  have nt : ¬ SameRow Q t o := fun h => nq ((am_zero w ut).mpr (.inr h))
  have left : BYChord Q e o n e u o e n e :=
    ⟨pt.1,on',live,o,e,am_zero_right w ru,pt,un,am_one_left⟩
  have right : BYChord Q e o n e u j q t e :=
    ⟨zr_mul w other.1 other.1 nn,jn,nt,n,q,uj,other,ut,am_one_left⟩
  refine ⟨pt,other,live,?_,t,jn,left,right,?_⟩
  · intro x U hit
    refine ⟨⟨fun reach => reach _ closed am_refl,?_⟩,sign x U hit⟩
    intro xo S rule seed
    exact rule o e o e x U pt pt hit ((by_finite_third w pt am_refl am_refl).mpr xo) seed seed
  intro C seq s a b rs ra na rb nb
  have cube : hs_cube Q e o e e := ⟨e,am_one_left,am_one_left⟩
  have diff : ¬ SameRow Q o j := fun h => aq_live w nn live live (am_rev h)
  have fit := by_fit (v:=n) w kc lc hi hp pn two en seq cube hu nu un left right diff
    am_one_left rs ra na rb nb
  exact ⟨fun yes => (fit.mp yes).1,fun order => fit.mpr ⟨order,un⟩⟩

#print axioms BYExample
#print axioms by_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

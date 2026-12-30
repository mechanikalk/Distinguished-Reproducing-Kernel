import BPGrow
import BPReading
import BPDrop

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


variable {g h A B C G H R S T U V : X}

/-- When Bx is odd and B even, the trace read at x has an odd
    numerator at scale B². This uses the actual prime probe. -/
theorem bp_trace_odd (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (prime : CountPrime Q e o n) (en : IntrinsicSum Q e n q)
    (rx : ZRational Q e o x) (read : BPTrace Q e o K L i p x t)
    (hB : Whole Q e o B) (ev : BPEven Q e o n B)
    (Bx : am_mul Q e o B x A) (hA : Whole Q e o A) (odd : ¬ BPEven Q e o n A)
    (BB : am_mul Q e o B B C) :
    ∃ u, am_mul Q e o C t u ∧ Whole Q e o u ∧ ¬ BPEven Q e o n u := by
  obtain ⟨a,ea,trace⟩ := read
  have grp := an_group w
  have rB := ad_axis w Bx
  have ra := az_diff_axis w am_unit (zr_axis w rx) ea
  obtain ⟨s,Ba,_⟩ := am_total w rB a
  have sum := ag_distrib w ea (am_one_right w rB) Ba Bx
  obtain ⟨v,Bv⟩ := grp.reversible.onto B o
  have hs := whole_add w hA (whole_neg w hB Bv) (ro_back w (an_swap w sum) Bv)
  have os : ¬ BPEven Q e o n s := fun es => odd (bp_even_add w ev es sum)
  obtain ⟨z,aa,_⟩ := am_total w ra a
  obtain ⟨S,ss,_⟩ := am_total w (am_closed w Ba ra) s
  have rC := am_closed w BB rB
  obtain ⟨H,Cq,_⟩ := am_total w rC q
  obtain ⟨u,Ct,_⟩ := am_total w rC t
  have qt := (hj_trace w kc lc hi hp pn aa en).mp trace
  have add := ag_distrib w qt Cq (aq_quad w Ba Ba BB aa ss) Ct
  have hq : Whole Q e o q := .inl (count_add w (count_one w) prime.1 en)
  have eh := bp_even_times w (bp_even_times w ev hB BB) hq Cq
  exact ⟨u,Ct,whole_add w (whole_mul w (whole_mul w hB hB BB) hq Cq) (whole_mul w hs hs ss) add,
    fun eu => bp_odd_product w prime hs hs os os ss (bp_even_diff w eu eh (an_swap w add))⟩

/-- Either a whole abscissa reading or a whole prime trace at the
    proposed scale forces the very same divisibility. -/
theorem bp_both (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (prime : CountPrime Q e o n) (en : IntrinsicSum Q e n q)
    (rx : ZRational Q e o x) (nb : ¬ SameRow Q b o) (hb : Whole Q e o b)
    (bg : am_mul Q e o b g B) (eg : BPEven Q e o n g)
    (hB : Whole Q e o B) (Bx : am_mul Q e o B x A)
    (hA : Whole Q e o A) (odd : ¬ BPEven Q e o n A)
    (hd : rc_count Q e o d) (db : am_mul Q e o d b H) (no : ¬ CountDvd Q e o n d) :
    (∀ u, am_mul Q e o H x u → ¬ Whole Q e o u) ∧
    ∀ t u, BPTrace Q e o K L i p x t → am_mul Q e o H t u → ¬ Whole Q e o u := by
  refine ⟨fun _ ux hu => no (bp_divides w prime hA odd nb bg eg Bx hd db ux hu),?_⟩
  intro t u read tu hu
  have rB := ad_axis w Bx
  obtain ⟨C,BB,_⟩ := am_total w rB B
  obtain ⟨s,hs,ns⟩ := id eg
  have rg := am_closed w ns (am_star_axis w (whole_real w hs))
  have eB := bp_even_times w eg hb (aq_comm w bg rg)
  obtain ⟨V,Ct,hV,oV⟩ := bp_trace_odd w kc lc hi hp pn prime en rx read hB eB Bx hA odd BB
  obtain ⟨G,gB,_⟩ := am_total w rg B
  obtain ⟨_,bG,_⟩ := am_total w (ad_axis w bg) G
  have eq := am_assoc w bg gB BB bG
  exact no (bp_divides w prime hV oV nb (am_move w bG am_refl am_refl (am_rev eq))
    (bp_even_times w eg hB gB) Ct hd db tu hu)

#print axioms bp_trace_odd
#print axioms bp_both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

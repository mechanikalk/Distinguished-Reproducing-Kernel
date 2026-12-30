import RHEarlyPairHit
import RHEarlyConjAdd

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


/-- Add in the second slot at arbitrary points. When the direct
    normalization misses, turn all arguments together. The turned
    readings are the adjoints, which already preserve addition. -/
theorem early_linear (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (r : RawRead Q e x y a) (s : RawRead Q e x z b)
    (sum : IntrinsicSum Q y z t) (add : AxisSum Q f o a b u) : RawRead Q e x t u := by
  obtain ⟨run,total⟩ := (raw_whole sym loop).mp whole
  have comm : hs_pair_order Q := early_order sym loop zero rot fe run slide oe
  rcases early_pair_split sym loop zero rot fe run cover x with xo|⟨_,_,_,h,xv,ve⟩
  · obtain ⟨c,xc⟩ := rot.1.left x
    rcases early_pair_split sym loop zero rot fe run cover c with co|⟨_,_,_,h,cv,ve⟩
    · obtain ⟨q,oq⟩ := rot.1.left o
      have zq := (rot.1.origin oq).mp zero
      have cq : Same Q e c q := fun i ei => (co i ei).trans
        ⟨fun p => (zero i p).elim,fun p => (zq i p).elim⟩
      have row := both x o ((frame_directional sym).mpr xo)
        ((frame_directional sym).mpr (hs_turn_same rot.1.flip fe xc oq cq))
      have zx : Origin Q x := fun i p => zero i ((row i).mp p)
      have za := early_pair_zero zx r
      have zb := early_pair_zero zx s
      obtain ⟨l,read⟩ := total x t
      have zl := early_pair_zero zx read
      have oa : SameRow Q o a := fun i => ⟨fun p => (zero i p).elim,fun p => (za i p).elim⟩
      have lu := axis_sum_single sym loop zero rot fe run cover both
        (axis_sum_move sym (axis_sum_left o f b) oa am_refl
          (show SameRow Q b l from fun i => ⟨fun p => (zb i p).elim,fun p => (zl i p).elim⟩)) add
      exact early_rename sym loop run read lu
    obtain ⟨i,yi⟩ := rot.1.left y
    obtain ⟨j,zj⟩ := rot.1.left z
    obtain ⟨k,tk⟩ := rot.1.left t
    obtain ⟨m,am,_,left⟩ := raw_involution sym loop run r.1
    obtain ⟨n,bn,_,right⟩ := raw_involution sym loop run s.1
    have first := raw_of_match sym loop run am.1 (raw_chain
      (early_pair_turn sym loop zero rot fe slide oe run xc yi) ((left _ _).mp r).2.1)
    have second := raw_of_match sym loop run bn.1 (raw_chain
      (early_pair_turn sym loop zero rot fe slide oe run xc zj) ((right _ _).mp s).2.1)
    obtain ⟨l,mn⟩ := axis_sum_total sym loop zero run slide oe (frame_direction.mp am.1) n
    have result := early_pair_hit sym loop zero rot fe whole cover both comm h cv ve first second
      (push_sum rot.1 yi zj tk sum) mn
    have ul := early_conj_add sym loop zero rot fe slide oe run cover both
      (frame_direction.mp s.1) am bn add mn
    have tx := raw_chain (raw_flip (early_pair_turn sym loop zero rot fe slide oe run xc tk))
      result.2.1
    have eu := axis_sum_closed sym loop zero rot fe run cover add (frame_direction.mp s.1)
    exact raw_of_match sym loop run (frame_direction.mpr eu)
      (raw_transpose sym (raw_chain tx (raw_flip ul.2.1)))
  exact early_pair_hit sym loop zero rot fe whole cover both comm h xv ve r s sum add

#print axioms early_linear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

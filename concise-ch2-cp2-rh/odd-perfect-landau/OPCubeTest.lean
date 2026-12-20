import OPCubeNormFar

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Above the strict cubic threshold, a single prime divisor
    in the unit class determines the whole norm. -/
theorem op_cube_test (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dx : CountDvd Q e o d x)
    (dd : am_mul Q e o d d r) (dr : am_mul Q e o d r s) (low : Smaller Q e o a s) :
    CountPrime Q e o b ↔
      ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p b ∧ CongruentCount Q e o d p e := by
  constructor
  · intro prime
    obtain ⟨i,hi,di⟩ := cd_trans w dx ⟨x,hx,xx⟩
    exact ⟨b,prime,cd_self w prime.1,
      residue_symm (residue_add_multiple w (count_one w) hd nd hi di (an_swap w ae))⟩
  rintro ⟨p,hp,⟨q,hq,pq⟩,pd⟩
  have qe := (hs_row_cases w q e).resolve_right (fun ne =>
    read_no_back w low (op_cube_limit w hx xx ae hp.1 hp.2.2.1 hq ne pq hd nd dx pd dd dr).1)
  have bp := am_congr w pq (am_one_right w (cd_axis w hp.1)) am_refl qe
  have ha := count_mul w hx hx xx
  exact ⟨rc_succ ha ae,roc_live w ha ae,fun be => hp.2.2.1 (am_trans (am_rev bp) be),
    fun i j hi hj ij => hp.2.2.2 i j hi hj (am_move w ij am_refl am_refl bp)⟩

/-- On the boundary, cancellation recovers a common root t.
    The modulus is t² and the input is t³, so the norm splits
    whenever the modulus exceeds one. -/
theorem op_cube_equal (w : rw_marked Q e o f M D P)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (de : ¬ SameRow Q d e)
    (dx : CountDvd Q e o d x) (dd : am_mul Q e o d d r) (dr : am_mul Q e o d r a) :
    (∃ t, rc_count Q e o t ∧ am_mul Q e o t t d ∧ am_mul Q e o t d x) ∧
      ¬ CountPrime Q e o b := by
  obtain ⟨t,ht,dt⟩ := dx
  obtain ⟨u,_,tt⟩ := cd_mul w ht ht
  have ru := aq_quad w dt dt dd tt xx
  have rd := aq_comm w dr (cd_axis w (count_mul w hd hd dd))
  have ud := (am_cancel w (aq_live w dd nd nd) ru rd).mpr am_refl
  have sq := am_move w tt am_refl am_refl ud
  have td := aq_comm w dt (cd_axis w ht)
  have nt : ¬ SameRow Q t o := fun h => nd ((am_zero w sq).mpr (.inl h))
  have te : ¬ SameRow Q t e := fun h => de (am_congr w sq am_one_left h h)
  exact ⟨⟨t,ht,sq,td⟩,op_cube_norm w ht nt te sq td xx ae⟩

#print axioms op_cube_test
#print axioms op_cube_equal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

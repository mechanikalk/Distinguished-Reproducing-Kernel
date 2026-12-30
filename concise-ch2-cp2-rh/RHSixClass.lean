import RHSixUnit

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
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- The kernel of the sixth power, without an enumeration. -/
def MuSix (Q : X → X → Prop) (e o z : X) :=
  ∃ t, hs_cube Q e o z t ∧ am_mul Q e o t t e

theorem sign_unit (w : rw_marked Q e o f M D P) (neg : IntrinsicSum Q e n o) :
    am_mul Q e o n n e := by
  have rn := az_diff_axis w am_unit (am_null w) neg
  obtain ⟨x,nn,_⟩ := am_total w rn n
  exact am_move w nn am_refl am_refl (an_unique w
    (ag_distrib w neg (am_one_right w rn) nn (am_zero_right w rn)) (an_swap w neg))

theorem sign_mul (w : rw_marked Q e o f M D P) (neg : IntrinsicSum Q e n o)
    (op : IntrinsicSum Q x y o) : am_mul Q e o n x y := by
  obtain ⟨_,nx,_⟩ := am_total w (az_diff_axis w am_unit (am_null w) neg) x
  exact am_move w nx am_refl am_refl
    (an_unique w (ad_right w (an_group w) neg am_one_left nx am_zero_left) op)

theorem sixth_norm (w : rw_marked Q e o f M D P)
    (root : MuSix Q e o z) : NormAt Q e o z e := by
  obtain ⟨t,cube,tt⟩ := root
  have rt := ad_axis w tt
  have star : am_star Q e o t t := by
    rcases an_order_two w tt with et|et
    · exact am_star_move w am_star_one et et
    exact an_self w et
  obtain ⟨a,zz,za⟩ := cube
  obtain ⟨v,_,zv,_⟩ := am_star_total w (ad_axis w zz)
  exact ⟨v,zv,hs_cube_modulus w star zv ⟨e,tt,am_one_right w rt⟩ ⟨a,zz,za⟩ tt⟩

/-- If z³ = -1 and z is not -1, equal cubes force z²+1=z. -/
theorem sixth_quadratic (w : rw_marked Q e o f M D P)
    (neg : IntrinsicSum Q e n o) (cube : hs_cube Q e o z n) (ne : ¬ SameRow Q z n) :
    ∃ k, am_mul Q e o z z k ∧ IntrinsicSum Q k e z := by
  have rn := az_diff_axis w am_unit (am_null w) neg
  obtain ⟨a,zz,za⟩ := cube
  have rz := ad_axis w zz
  obtain ⟨k,rk,zn,_⟩ := ah_sum w rz rn
  obtain ⟨p,zp,_⟩ := am_total w rz n
  have kk := hs_equal_cubes w ⟨a,zz,za⟩
    ⟨e,sign_unit w neg,am_one_right w rn⟩ ne am_refl zn zp
  have ke := ro_back w zn (an_swap w neg)
  obtain ⟨q,kz',_⟩ := am_total w rk z
  have pn := az_rotate w (ag_distrib w (an_swap w neg) zp (am_one_right w rz)
    (am_zero_right w rz)) zn ((an_group w).reversible.toProbeSum.zero (ra_origin w) n).1
  have kz := am_move w kz' am_refl am_refl
    ((an_group w).single (ag_distrib w ke kk (am_one_right w rk) kz') pn)
  have na := ad_right w (an_group w) ke kz am_one_left zz
  exact ⟨k,am_move w zz am_refl am_refl ((an_group w).single na (an_swap w zn)),ke⟩

theorem sixth_odd (w : rw_marked Q e o f M D P) (pair : SixthPair Q e o u v)
    (neg : IntrinsicSum Q e n o) (cube : hs_cube Q e o z n) :
    SameRow Q z n ∨ SameRow Q z u ∨ SameRow Q z v := by
  rcases hs_row_cases w z n with eq|ne
  · exact .inl eq
  obtain ⟨k,zz,ke⟩ := sixth_quadratic w neg cube ne
  have g := an_group w
  obtain ⟨b,vb⟩ := g.reversible.onto v o
  have uu := sixth_square w pair vb
  have be := an_swap w (ro_back w pair.2.1 vb)
  obtain ⟨p,up⟩ := g.reversible.onto u z
  obtain ⟨t,uz⟩ := g.reversible.toProbeSum.total u z
  rcases hs_row_cases w e t with eq|ne
  · exact .inr (.inr (g.cancel uz pair.2.1 (am_rev eq)))
  obtain ⟨i,bp⟩ := g.reversible.toProbeSum.total b p
  obtain ⟨j,ep⟩ := g.reversible.toProbeSum.total e p
  have ie := defect_assoc w bp (an_swap w ep) (az_rotate w be ep up)
  have ik := g.cancel (an_swap w ie) (an_swap w ke) am_refl
  have po := hs_square_gap w zz uu up ((ag_rows w am_refl am_refl ik).mp bp) uz ne
  exact .inr (.inl (am_rev ((rc_add_zero w po).mp up)))

/-- Every element of the central kernel is one of the six displayed
    phases. Use the negative of z when its cube is one. -/
theorem sixth_cases (w : rw_marked Q e o f M D P) (pair : SixthPair Q e o u v)
    (neg : IntrinsicSum Q e n o) (root : MuSix Q e o z) :
    SameRow Q z e ∨ SameRow Q z u ∨ IntrinsicSum Q v z o ∨
      SameRow Q z n ∨ IntrinsicSum Q u z o ∨ SameRow Q z v := by
  obtain ⟨t,⟨k,zz,zk⟩,tt⟩ := root
  rcases an_order_two w tt with et|et
  · obtain ⟨y,zy⟩ := (an_group w).reversible.onto z o
    have y3 := hs_cube_product w ⟨e,sign_unit w neg,am_one_right w (ad_axis w (sign_unit w neg))⟩
      ⟨k,zz,am_move w zk am_refl am_refl (am_rev et)⟩ (sign_mul w neg zy)
      (am_one_right w (ad_axis w (sign_unit w neg)))
    rcases sixth_odd w pair neg y3 with yn|yu|yv
    · exact .inl (an_unique w (an_swap w ((ag_rows w am_refl yn am_refl).mp zy)) (an_swap w neg))
    · exact .inr (.inr (.inr (.inr (.inl (an_swap w ((ag_rows w am_refl yu am_refl).mp zy))))))
    exact .inr (.inr (.inl (an_swap w ((ag_rows w am_refl yv am_refl).mp zy))))
  rcases sixth_odd w pair neg ⟨k,zz,am_move w zk am_refl am_refl (an_unique w et neg)⟩ with zn|zu|zv
  · exact .inr (.inr (.inr (.inl zn)))
  · exact .inr (.inl zu)
  exact .inr (.inr (.inr (.inr (.inr zv))))

#print axioms MuSix
#print axioms sign_unit
#print axioms sign_mul
#print axioms sixth_norm
#print axioms sixth_quadratic
#print axioms sixth_odd
#print axioms sixth_cases
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

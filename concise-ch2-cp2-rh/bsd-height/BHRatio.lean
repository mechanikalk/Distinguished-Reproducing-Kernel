import BHForm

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

/-- A square on the rational rows supplies two coprime counts.
    The sign of the starting root does not matter. -/
theorem bh_ratio (w : rw_marked Q e o f M D P) (sq : BPSquare Q e o r) :
    ∃ a b A B, rc_count Q e o a ∧ rc_count Q e o b ∧ ¬ SameRow Q b o ∧
      CountCoprime Q e o a b ∧ am_mul Q e o a a A ∧ am_mul Q e o b b B ∧
      am_mul Q e o B r A := by
  obtain ⟨u,ru,uu⟩ := sq
  have root : ∃ v, ZRational Q e o v ∧ ro_real_square Q e o v ∧ am_mul Q e o v v r := by
    rcases rr_sign w (zr_real w ru) with pos|⟨v,pos,uv⟩
    · exact ⟨u,ru,pos,uu⟩
    exact ⟨v,zr_neg w ru uv,pos,bs_neg_sq w uu uv⟩
  obtain ⟨v,rv,pv,vv⟩ := root
  obtain ⟨a,b,ha,hb,nb,cop,bv⟩ := bf_count_reduce w rv pv
  obtain ⟨B,_,bb⟩ := cd_mul w hb hb
  obtain ⟨A,Br,_⟩ := am_total w (am_closed w bb (cd_axis w hb)) r
  exact ⟨a,b,A,B,ha,hb,nb,cop,aq_quad w bb vv bv bv Br,bb,Br⟩

/-- When the square is itself a count, no denominator remains. -/
theorem bh_root (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (sq : BPSquare Q e o r) :
    ∃ a, rc_count Q e o a ∧ am_mul Q e o a a r := by
  obtain ⟨a,b,A,B,ha,hb,_,cop,aa,bb,Br⟩ := bh_ratio w sq
  have bA : CountDvd Q e o b A := cd_trans w ⟨b,hb,bb⟩ ⟨r,hr,Br⟩
  have be := bf_count_square w ha cop aa b hb (cd_self w hb) bA
  have Be := am_congr w bb am_one_left be be
  exact ⟨a,ha,am_move w aa am_refl am_refl (am_congr w Br am_one_left Be am_refl)⟩

theorem bh_whole (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (h : SameRow Q x c ∨ IntrinsicSum Q x c o) :
    Whole Q e o x := by
  rcases h with eq|neg
  · exact .inl (count_move w hc (am_rev eq))
  exact .inr ⟨c,hc,an_swap w neg⟩

theorem bh_diff (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hz : rc_count Q e o z) (xy : IntrinsicSum Q x y z) : Whole Q e o y := by
  obtain ⟨_,nx⟩ := (an_group w).reversible.onto x o
  exact whole_sub w hz hx nx (ro_back w (an_swap w xy) nx)

#print axioms bh_ratio
#print axioms bh_root
#print axioms bh_whole
#print axioms bh_diff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import BUChain
import BUMask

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X}

/-- At B = 0 read the equation without the two blank additions. -/
theorem bu_plain (w : rw_marked Q e o f M D P)
    (pt : BUPoint Q e o A o x y) :
    ∃ r s t, hs_cube Q e o x r ∧ am_mul Q e o A x s ∧ am_mul Q e o y y t ∧
      IntrinsicSum Q r s t := by
  obtain ⟨_,_,r,s,t,u,v,cube,ax,rs,to',yy,vo⟩ := pt
  have tv := am_trans ((rc_add_zero w am_refl).mp to') (am_rev ((rc_add_zero w am_refl).mp vo))
  exact ⟨r,s,v,cube,ax,yy,(ag_rows w am_refl am_refl tv).mp rs⟩

theorem bu_origin (w : rw_marked Q e o f M D P) (hA : Whole Q e o A) :
    BUPoint Q e o A o o o := by
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  have rat := zr_whole w (show Whole Q e o o from .inl (rc_null am_refl))
  exact ⟨rat,rat,o,o,o,o,o,⟨o,am_zero_left,am_zero_left⟩,
    am_zero_right w (am_star_axis w (whole_real w hA)),zero,zero,am_zero_left,zero⟩

/-- On this member a line through the blank position has blank
    intercept. If it repeats that position, z = m² and (mz)² = z³,
    so the remaining term Az must vanish. -/
theorem bu_stop (w : rw_marked Q e o f M D P)
    (na : ¬ SameRow Q A o) (xo : SameRow Q x o) (yo : SameRow Q y o)
    (line : BULine Q e o A o x y z) : SameRow Q z o := by
  obtain ⟨m,b,s,t,_,_,⟨u,r,first,mx,rb⟩,_,⟨v,l,last,mz,lb⟩,xy,sz,mm⟩ := line
  obtain ⟨a,d,i,⟨_,_,xp⟩,ax,uu,ad⟩ := bu_plain w first
  have ao := (am_zero w xp).mpr (.inl xo)
  have di := (rc_add_zero w ((am_zero w ax).mpr (.inr xo))).mp ad
  have uo := (am_zero w uu).mp (am_trans (am_rev di) ao)
  have ro' := (am_zero w mx).mpr (.inr xo)
  have bo := am_trans ((rc_add_zero w ro').mp (an_swap w rb)) (uo.elim (fun h => h) (fun h => h))
  have lv := (rc_add_zero w bo).mp lb
  have so := am_trans (am_rev ((rc_add_zero w yo).mp xy)) xo
  have zt := (rc_add_zero w so).mp (an_swap w sz)
  obtain ⟨c,d,j,⟨k,zz,zk⟩,az,vv,cd⟩ := bu_plain w last
  have ll := aq_quad w (am_move w mm am_refl am_refl (am_rev zt)) zz mz mz zk
  have cj := am_congr w ll vv lv lv
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) c).2
  exact ((am_zero w az).mp ((an_group w).cancel cd zero (am_rev cj))).resolve_left na

/-- The blank point is present and generates just its own row.
    It cannot supply a first direction. -/
theorem bu_torsion (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (na : ¬ SameRow Q A o) :
    BUPoint Q e o A o o o ∧
    (∀ x, BUSpan Q e o A o (fun _ => False) o x ↔ SameRow Q x o) ∧
    ¬ BUFree Q e o A o (fun _ => False) o := by
  have pt := bu_origin w hA
  have closed : BUClosed Q e o A o (fun x => SameRow Q x o) :=
    ⟨fun _ xo => bu_live_move w ⟨o,pt⟩ (am_rev xo),
      fun _ _ xo xy => am_trans (am_rev xy) xo,fun _ _ _ => bu_stop w na⟩
  have only : ∀ x, BUSpan Q e o A o (fun _ => False) o x → SameRow Q x o :=
    fun _ got => got _ closed (fun _ h => h.elim) am_refl
  refine ⟨pt,fun x => ⟨only x,fun xo H ok _ hit => ok.2.1 o x hit (am_rev xo)⟩,?_⟩
  intro free
  obtain ⟨y,oy,_,no⟩ := free.2 o bu_seed free.1
  exact no (fun _ ok _ hit => ok.2.1 y o hit (only y oy))

#print axioms bu_plain
#print axioms bu_origin
#print axioms bu_stop
#print axioms bu_torsion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

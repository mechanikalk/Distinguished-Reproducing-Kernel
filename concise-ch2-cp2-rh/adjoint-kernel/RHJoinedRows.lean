import RHJoinedReflection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

theorem joined_move (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lval : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (same : SameRow Q x y) (read : EvenCell Q e o K L x u v) : EvenCell Q e o K L y u v := by
  obtain ⟨r,l,s,kr,ll,ls,rs⟩ := read
  have move {z : X} := ac_move (y := u) (z := z) w same am_refl (am_refl (x := z))
  exact ⟨r,l,s,(kval _ _ _).mpr (move.1 ((kval _ _ _).mp kr)),
    (lval _ _ _).mpr (move.2 ((lval _ _ _).mp ll)),ls,rs⟩

/-- Agreement of the whole even rows implies equality of diagonal
    and crossed sums. Only the two original columns are needed. -/
theorem joined_rows (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lval : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (same : ∀ u v, EvenCell Q e o K L x u v ↔ EvenCell Q e o K L y u v)
    (xa : EvenCell Q e o K L x x a) (yb : EvenCell Q e o K L y y b)
    (xc : EvenCell Q e o K L x y c) (yg : EvenCell Q e o K L y x g)
    (ab : IntrinsicSum Q a b i) (gc : IntrinsicSum Q g c j) :
    SameRow Q j i := by
  have ga := joined_unique w kval lval yg ((same x a).mp xa)
  have cb := joined_unique w kval lval xc ((same y b).mpr yb)
  exact (an_group w).single ((ag_rows w ga cb am_refl).mp gc) ab

/-- Comparing x to y = 1-x* needs no strip or radius bound. -/
theorem joined_exact (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lval : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e t) (three : IntrinsicSum Q t e n) (six : IntrinsicSum Q n n h)
    (xx : am_mul Q e o x x u) (yy : am_mul Q e o y y v)
    (vd : IntrinsicSum Q v d u) (dn : NormAt Q e o d q)
    (hw : am_mul Q e o H W d) (nw : ¬ SameRow Q W o)
    (yh : IntrinsicSum Q y H x) (line : SameRow Q H o ↔ Critical Q e o x)
    (hq : am_mul Q e o h q r) :
    (∀ a b c g, EvenCell Q e o K L x x a → EvenCell Q e o K L y y b →
        EvenCell Q e o K L x y c → EvenCell Q e o K L y x g →
        ∃ i j, IntrinsicSum Q a b i ∧ IntrinsicSum Q g c j ∧ IntrinsicSum Q j r i ∧
          (SameRow Q j i ↔ Critical Q e o x)) ∧
    ((∀ u v, EvenCell Q e o K L x u v ↔ EvenCell Q e o K L y u v) ↔ Critical Q e o x) := by
  have zero : SameRow Q d o ↔ Critical Q e o x :=
    ⟨fun hd => line.mp (((am_zero w hw).mp hd).resolve_right nw),
     fun hx => (am_zero w hw).mpr (.inl (line.mpr hx))⟩
  have all : ∀ a b c g, EvenCell Q e o K L x x a → EvenCell Q e o K L y y b →
        EvenCell Q e o K L x y c → EvenCell Q e o K L y x g →
        ∃ i j, IntrinsicSum Q a b i ∧ IntrinsicSum Q g c j ∧ IntrinsicSum Q j r i ∧
          (SameRow Q j i ↔ Critical Q e o x) := by
    intro a b c g xa yb xc yg
    obtain ⟨i,j,_,ab,gc,mul,jr,_,_,eq⟩ :=
      joined_distance w kval lval two three six xx yy vd dn xa yb xc yg
    exact ⟨i,j,ab,gc,(ag_rows w am_refl (am_congr w mul hq am_refl am_refl)
      am_refl).mp jr,eq.trans zero⟩
  refine ⟨all,?_,?_⟩
  · intro same
    obtain ⟨_,xa⟩ := joined_total w kval lval x x
    obtain ⟨_,yb⟩ := joined_total w kval lval y y
    obtain ⟨_,xc⟩ := joined_total w kval lval x y
    obtain ⟨_,yg⟩ := joined_total w kval lval y x
    obtain ⟨_,_,ab,gc,_,eq⟩ := all _ _ _ _ xa yb xc yg
    exact eq.mp (joined_rows w kval lval same xa yb xc yg ab gc)
  intro crit u' v'
  have yx := (rc_add_zero w (line.mpr crit)).mp yh
  exact ⟨joined_move w kval lval (am_rev yx),joined_move w kval lval yx⟩

#print axioms joined_move
#print axioms joined_rows
#print axioms joined_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

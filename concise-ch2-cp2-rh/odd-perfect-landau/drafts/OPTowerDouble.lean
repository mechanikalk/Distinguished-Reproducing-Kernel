import OPTowerCube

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

/-- If x is idempotent and b agrees with dx, then b² agrees
    with db. For b above d their positive gap contains l. -/
theorem op_tower_double (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x z)
    (idem : CongruentCount Q e o l z x)
    (hd : rc_count Q e o d) (dx : am_mul Q e o d x y)
    (agree : CongruentCount Q e o l b y)
    (bb : am_mul Q e o b b c) (db : am_mul Q e o d b t) :
    CongruentCount Q e o l c t ∧ (Smaller Q e o d b → Within Q e o l c) := by
  have hy := count_mul w hd hx dx
  have hb := (residue_counts w hl agree).1
  obtain ⟨q,hq,dd⟩ := cd_mul w hd hd
  obtain ⟨a,_,yy⟩ := cd_mul w hy hy
  obtain ⟨m,_,dy⟩ := cd_mul w hd hy
  have qa := aq_quad w dx dx dd xx yy
  have qm := am_compose w dd dx dy
  have am := residue_mul_right w hl nl idem hq (am_reverse w qa) (am_reverse w qm)
  have ca := residue_mul w hl nl agree agree bb yy
  have tm := residue_mul_right w hl nl agree hd (am_reverse w db) (am_reverse w dy)
  have ct := residue_trans w hl ca (residue_trans w hl am (residue_symm tm))
  refine ⟨ct,?_⟩
  intro low
  have nb : ¬ SameRow Q b o := fun bo =>
    read_no_back w low ⟨d,hd,an_swap w ((rc_add_zero w bo).mpr am_refl)⟩
  obtain ⟨i,hi,ni,ti⟩ := op_growth_three_scale w hb nb low (am_reverse w db) bb
  have li := residue_gap_dvd w hl hi ti (residue_symm ct)
  exact within_trans w (divisor_within w hl ni li) ⟨t,count_mul w hd hb db,an_swap w ti⟩

/-- Read the first sum at r−1 and add one. The identity
    (2a)x = u(p+1) then gives a square comparison for u(k+2).
    The second sum need only divide the power r^k. -/
theorem op_tower_index {A : X} (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k A)
    (first : DivisorRead Q e o A h p)
    (second : DivisorRead Q e o x i s) (sa : CountDvd Q e o s A)
    (hl : rc_count Q e o l) (le : IntrinsicSum Q l e r)
    (ha : rc_count Q e o a) (aa : IntrinsicSum Q a a d)
    (hu : rc_count Q e o u) (pe : IntrinsicSum Q p e n)
    (dx : am_mul Q e o d x y) (un : am_mul Q e o u n y)
    (ke : IntrinsicSum Q k e g) (ge : IntrinsicSum Q g e m)
    (um : am_mul Q e o u m b) (bb : am_mul Q e o b b c)
    (db : am_mul Q e o d b t) :
    CongruentCount Q e o l c t ∧ (Smaller Q e o d b → Within Q e o l c) := by
  have nl : ¬ SameRow Q l o := fun lo =>
    hr.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
  have hx := (count_read_counts w second.2).1
  obtain ⟨z,_,xx⟩ := cd_mul w hx hx
  have idem := op_idempotent_sum w hr pow hl le second sa xx
  have one := count_one w
  have re := residue_symm (residue_add_multiple w one hl nl one
    (am_one_right w (cd_axis w hl)) (an_swap w le))
  have gp := residue_symm (op_power_residue w hr pow first hl nl re ke)
  have mn := residue_add_right w hl nl gp one ge pe
  have by' := residue_mul_right w hl nl mn hu (am_reverse w um) (am_reverse w un)
  exact op_tower_double w hl nl hx xx idem (count_add w ha ha aa) dx by' bb db

#print axioms op_tower_double
#print axioms op_tower_index
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

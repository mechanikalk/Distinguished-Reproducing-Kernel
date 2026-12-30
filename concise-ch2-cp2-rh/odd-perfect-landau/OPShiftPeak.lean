import OPShiftFixed

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}


/-- Among positive readings indexed from zero through m, take a
    reading with maximal multiplicity at p. Every power of p dividing
    any reading in the interval then divides this one. -/
theorem op_shift_peak_part (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hp : CountPrime Q e o p) (G : X → X → Prop)
    (all : ∀ j, rc_count Q e o j → ∃ n, G j n)
    (live : ∀ j n, rc_count Q e o j → G j n → rc_count Q e o n ∧ ¬ SameRow Q n o)
    (single : ∀ j k n c, SameRow Q j k → G j n → G k c → SameRow Q n c) :
    ∃ k c, rc_count Q e o k ∧ Within Q e o k m ∧ G k c ∧
      ∀ j n, rc_count Q e o j → Within Q e o j m → G j n → OPPrimePart Q e o p n c := by
  let T : X → X → Prop := fun j l => ∃ n, G j n ∧ CountMultiplicity Q e o p n l
  have total : ∀ j, rc_count Q e o j → ∃ l, T j l := by
    intro j hj
    obtain ⟨n,jn⟩ := all j hj
    obtain ⟨hn,nn⟩ := live j n hj jn
    obtain ⟨l,tl⟩ := tally_exists w (hit_weight w p) hn nn
    exact ⟨l,n,jn,tl⟩
  have counts : ∀ j l, rc_count Q e o j → T j l → rc_count Q e o l := by
    rintro _ _ _ ⟨_,_,tl⟩
    exact tally_output w (hit_weight w p) tl
  have unique : ∀ j k l i, rc_count Q e o j → rc_count Q e o k →
      SameRow Q j k → T j l → T k i → SameRow Q l i := by
    rintro j k l i _ _ jk ⟨n,jn,tl⟩ ⟨c,kc,ti⟩
    exact tally_unique w (hit_weight w p) (tally_move w tl (single j k n c jk jn kc) am_refl) ti
  obtain ⟨k,i,hk,km,⟨c,kc,ti⟩,top⟩ := op_peak_prefix w T total counts unique hm
  refine ⟨k,c,hk,km,kc,?_⟩
  intro j n hj jm jn t u pt un
  obtain ⟨hn,nn⟩ := live j n hj jn
  obtain ⟨l,tl⟩ := tally_exists w (hit_weight w p) hn nn
  exact (multiplicity_power_test w hp ti pt).mpr (within_trans w
    ((multiplicity_power_test w hp tl pt).mp un) (top j l hj jm ⟨n,jn,tl⟩))

/-- The norm at one shifted input carries every power of p seen
    among the norms at a + Fj for j from zero through m. -/
theorem op_shift_peak {F : X} (w : rw_marked Q e o f M D P)
    (hF : rc_count Q e o F) (ha : rc_count Q e o a) (hm : rc_count Q e o m)
    (hp : CountPrime Q e o p) :
    ∃ k v x b c, rc_count Q e o k ∧ Within Q e o k m ∧ am_mul Q e o F k v ∧
      IntrinsicSum Q a v x ∧ am_mul Q e o x x b ∧ IntrinsicSum Q b e c ∧
      ∀ j d y g n, rc_count Q e o j → Within Q e o j m → am_mul Q e o F j d →
        IntrinsicSum Q a d y → am_mul Q e o y y g → IntrinsicSum Q g e n →
        OPPrimePart Q e o p n c := by
  let G : X → X → Prop := fun j n => ∃ d y g, am_mul Q e o F j d ∧
    IntrinsicSum Q a d y ∧ am_mul Q e o y y g ∧ IntrinsicSum Q g e n
  have all : ∀ j, rc_count Q e o j → ∃ n, G j n := by
    intro j hj
    obtain ⟨d,hd,fj⟩ := cd_mul w hF hj
    obtain ⟨y,ad⟩ := (an_group w).reversible.toProbeSum.total a d
    have hy := count_add w ha hd ad
    obtain ⟨g,_,yy⟩ := cd_mul w hy hy
    obtain ⟨n,ge⟩ := (an_group w).reversible.toProbeSum.total g e
    exact ⟨n,d,y,g,fj,ad,yy,ge⟩
  have live : ∀ j n, rc_count Q e o j → G j n → rc_count Q e o n ∧ ¬ SameRow Q n o := by
    rintro j n hj ⟨d,y,g,fj,ad,yy,ge⟩
    have hy := count_add w ha (count_mul w hF hj fj) ad
    have hg := count_mul w hy hy yy
    exact ⟨rc_succ hg ge,roc_live w hg ge⟩
  have single : ∀ j k n c, SameRow Q j k → G j n → G k c → SameRow Q n c := by
    rintro j k n c jk ⟨d,y,g,fj,ad,yy,ge⟩ ⟨v,x,b,fk,av,xx,be⟩
    have dv := am_congr w fj fk am_refl jk
    have yx := (an_group w).single ((ag_rows w am_refl dv am_refl).mp ad) av
    have gb := am_congr w yy xx yx yx
    exact (an_group w).single ((ag_rows w gb am_refl am_refl).mp ge) be
  obtain ⟨k,c,hk,km,⟨v,x,b,fk,av,xx,be⟩,top⟩ :=
    op_shift_peak_part w hm hp G all live single
  exact ⟨k,v,x,b,c,hk,km,fk,av,xx,be,fun j d y g n hj jm fj ad yy ge =>
    top j n hj jm ⟨d,y,g,fj,ad,yy,ge⟩⟩

#print axioms op_shift_peak_part
#print axioms op_shift_peak
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

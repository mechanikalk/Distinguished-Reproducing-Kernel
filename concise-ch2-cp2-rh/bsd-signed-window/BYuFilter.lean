import BYtModel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z N : X}
variable {F G : X → X → Prop}

/-- Compare each signed double total with the square of its own
    endpoint, throughout one closed interval. -/
def BYuWindow (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (b N k : X) : Prop :=
  ∀ n u, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → Within Q e o n N →
    BOTotal Q e o F n u → BEBox Q e o e k n u

/-- Once n reaches 3 p b, both interpolation endpoints lie in the
    original interval. The spacing pays for one factor of p. -/
theorem byu_stride (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (hk : rc_count Q e o k)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e v)
    (vp : am_mul Q e o v p r) (rb : am_mul Q e o r b c)
    (old : BYuWindow Q e o F b N k)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (cn : Within Q e o c n)
    (nN : Within Q e o n N) (obs : BKAt Q e o F n p z) : BEBox Q e o p k n z := by
  obtain ⟨t,_,pb⟩ := cd_mul w hp hb
  have pt := be_mono w hp (be_pos w hb nb) (am_one_right w (cd_axis w hp)) pb
  have grp := an_group w
  obtain ⟨a,tp⟩ := grp.reversible.toProbeSum.total t p
  obtain ⟨s,ap⟩ := grp.reversible.toProbeSum.total a p
  obtain ⟨_,tt⟩ := grp.reversible.toProbeSum.total t t
  have tv := ad_right w grp three ((ri_double w two).mpr tt) am_one_left (bhc_assoc w vp pb rb)
  have sc := bds_harmonic_add w (bds_harmonic_add w (bo_inside w) pt tp tt) pt ap tv
  refine be_stride w data hp np (count_one w) hk (am_one_right w (cd_axis w hp)) hn nn ?_ obs
  rintro i y hi ⟨x,_,_,pi',xn,xp,yp,nz⟩ read
  have bi := be_order w hp np hb hi pb pi' (be_skip w tp xp
    (be_skip w ap yp (within_trans w sc (within_trans w cn nz))))
  have ix := be_mono w hi (be_pos w hp np) (am_one_right w (cd_axis w hi))
    (aq_comm w pi' (cd_axis w hi))
  have ni : ¬ SameRow Q i o := by
    obtain ⟨j,hj,bj⟩ := bi
    intro io
    exact nb (ro_proper w (roc_nonnegative w hb) (roc_nonnegative w hj)
      ((ag_rows w am_refl am_refl io).mp bj)).1
  exact old i y hi ni bi (within_trans w ix (within_trans w xn nN)) read

/-- Removing one prime column uses the original row and two spacings.
    Each contributes at most k times the endpoint square. -/
theorem byu_filter (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (ha : Whole Q e o a)
    (box : Box Q e o a p) (rel : BEFilter Q e o p a F G)
    (hk : rc_count Q e o k) (kk : IntrinsicSum Q k k l) (lk : IntrinsicSum Q l k m)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e v)
    (vp : am_mul Q e o v p r) (rr : am_mul Q e o r r d) (db : am_mul Q e o d b c)
    (old : BYuWindow Q e o F b N k) : BYuWindow Q e o G c N m := by
  have first := bk_stride w data hp np
  have second := bk_stride w first hp np
  have he := count_one w
  have pe := am_one_right w (cd_axis w hp)
  have hu := rc_succ he two
  have hr := count_mul w (rc_succ hu three) hp vp
  have nr := aq_live w vp (roc_live w hu three) np
  obtain ⟨j,hj,rb⟩ := cd_mul w hr hb
  have nj := aq_live w rb nr nb
  have rj := bhc_assoc w rr rb db
  have bj := divisor_within w hb nj ⟨r,hr,aq_comm w rb (cd_axis w hb)⟩
  have jc := divisor_within w hj (aq_live w rj nr nj) ⟨r,hr,aq_comm w rj (cd_axis w hj)⟩
  have once : BYuWindow Q e o (BKStride Q e o F p) j N k := by
    intro n z hn nn jn nN obs
    exact be_shrink w hp np he hk hn (bo_signed w (bo_sum_data w first) obs) pe
      (byu_stride w data hp np hk hb nb two three vp rb old hn nn jn nN obs)
  intro n t hn nn cn nN read
  have jn := within_trans w jc cn
  obtain ⟨x,base⟩ := (bo_sum_data w (bo_sum_data w data)).1 n hn nn
  obtain ⟨y,f1⟩ := (bo_sum_data w (bo_sum_data w first)).1 n hn nn
  obtain ⟨z,f2⟩ := (bo_sum_data w (bo_sum_data w second)).1 n hn nn
  obtain ⟨i,q,s,pz,ay,xi,tq⟩ := be_total w data out hp np ha rel hn nn base f1 f2 read
  have bi := be_factor w he pe pz
    (byu_stride w first hp np hk hj nj two three vp rj once hn nn cn nN f2)
  obtain ⟨_,_,pk⟩ := cd_mul w hp hk
  have hq := whole_mul w ha (bo_signed w (bo_sum_data w first) f1) ay
  have bq := be_reduce w hp np he hk hn hq pe pk
    (be_times w box ay pk (byu_stride w data hp np hk hb nb two three vp rb old hn nn jn nN f1))
  have bs := be_add w he hk hk (old n x hn nn (within_trans w bj jn) nN base) bi xi kk
  exact be_diff w he (count_add w hk hk kk) hk bs bq tq lk

#print axioms BYuWindow
#print axioms byu_stride
#print axioms byu_filter
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

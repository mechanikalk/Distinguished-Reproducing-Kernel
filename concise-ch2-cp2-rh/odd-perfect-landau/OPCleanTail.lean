import OPCleanJoin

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


/-- The square belongs to the same residual as the hit. Its size
    is bounded by the scan length. -/
def OPCleanBad (Q : X → X → Prop) (e o F k v j p : X) : Prop :=
  ∃ q c s, rc_count Q e o q ∧ OPNestHit Q e o F k v p q ∧ CountPrime Q e o c ∧
    Smaller Q e o j c ∧ am_mul Q e o c c s ∧ Within Q e o s k ∧ CountDvd Q e o s q

/-- For any finite selection of marks carrying a prime square above
    the cutoff j, j times their count is at most four scan lengths.
    A mark with several such witnesses needs only one. -/
theorem op_clean_tail {F : X} {S : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hf : rc_count Q e o F)
    (nf : ¬ SameRow Q F o) (df : CountDvd Q e o d F)
    (fk : am_mul Q e o F k u) (uv : Within Q e o u v)
    (four' : IntrinsicSum Q d d l) (hk : rc_count Q e o k) (lk : am_mul Q e o l k z)
    (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o)
    (prod : OPRowProduct Q e o S i y) (ji : am_mul Q e o j i t)
    (all : ∀ p, S p → OPCleanBad Q e o F k v j p) :
    Within Q e o t z := by
  have hd := rc_succ (count_one w) two
  have hz := count_mul w (count_add w hd hd four') hk lk
  obtain ⟨g,jk⟩ := (an_group w).reversible.toProbeSum.total j k
  refine rc_induct hk (fun r => ∀ j i y t (S : X → Prop), rc_count Q e o j → (¬ SameRow Q j o) →
    IntrinsicSum Q j r g → OPRowProduct Q e o S i y → am_mul Q e o j i t →
    (∀ p, S p → OPCleanBad Q e o F k v j p) → Within Q e o t z)
    ?_ ?_ j i y t S hj nj jk prod ji all
  · intro r ro j' i y t S hj' _ jr prod jt all
    rcases hs_row_cases w i o with io|ni
    · exact ⟨z,hz,an_swap w ((rc_add_zero w ((am_zero w jt).mpr (.inr io))).mpr am_refl)⟩
    obtain ⟨p,sp⟩ := op_crowd_row prod ni
    obtain ⟨_,c,_,_,_,pc,jc,cc,sk,_⟩ := all p sp
    have ck := within_trans w (divisor_within w pc.1 (aq_live w cc pc.2.1 pc.2.1)
      ⟨c,pc.1,cc⟩) sk
    exact (read_no_back w jc (within_trans w ck ⟨j,hj,
      (ag_rows w am_refl am_refl (am_rev ((rc_add_zero w ro).mp jr))).mp (an_swap w jk)⟩)).elim
  intro r r' _ ih rr j i y t S hj nj jr prod ji all
  obtain ⟨c,jc⟩ := (an_group w).reversible.toProbeSum.total j e
  have hc := rc_succ hj jc
  have nc := roc_live w hj jc
  obtain ⟨s,_,cc⟩ := cd_mul w hc hc
  have cases : ∀ p, S p → (CountPrime Q e o c ∧ Within Q e o s k ∧
      ∃ q, rc_count Q e o q ∧ OPNestHit Q e o F k v p q ∧ CountDvd Q e o s q) ∨
      OPCleanBad Q e o F k v c p := by
    intro p sp
    obtain ⟨q,x,y,hq,hit,px,jx,xx,yk,yq⟩ := all p sp
    rcases op_bound w px.1 hc with xc|cx
    · have eq := (hs_row_cases w x c).resolve_right fun ne =>
        read_no_back w jx ((op_band_remove w jc).mpr ⟨⟨px.1,px.2.1,xc⟩,ne⟩).2.2
      have ys := am_congr w xx cc eq eq
      refine .inl ⟨⟨hc,nc,fun ce => px.2.2.1 (am_trans eq ce),?_⟩,
        within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ys)⟩ yk,
        q,hq,hit,cd_move w yq ys am_refl⟩
      exact fun x y hx hy xy => px.2.2.2 x y hx hy (am_move w xy am_refl am_refl (am_rev eq))
    exact .inr ⟨q,x,y,hq,hit,px,cx,xx,yk,yq⟩
  obtain ⟨R,T,a,b,x,y,ab,first,rest,left,right⟩ := op_crowd_split w prod cases
  have ha := (op_row_counts w first).1
  have hb := (op_row_counts w rest).1
  obtain ⟨m,hm,jm⟩ := cd_mul w hj hc
  obtain ⟨h,_,ma⟩ := cd_mul w hm ha
  obtain ⟨n,_,cb⟩ := cd_mul w hc hb
  exact op_clean_join w hj jc jm ha hb hz ab ji ma cb
    (op_clean_row w two hf nf df fk uv four' hk lk hj nj jc jm cc first ma (fun p sp => (left p sp).2))
    (ih c b y n T hc nc (bezout_translate w (an_swap w rr) jc jr) rest cb (fun p sp => (right p sp).2))

#print axioms OPCleanBad
#print axioms op_clean_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

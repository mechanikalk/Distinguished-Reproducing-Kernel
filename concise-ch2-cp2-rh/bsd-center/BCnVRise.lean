import BCnGap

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

/-- At a shift from i to n = i + d the two full shifts add i + 1.
    What remains is the sum of the quotients at i + 1 and i + c. -/
theorem bcn_v_rise (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (db : IntrinsicSum Q d e b) (bc : IntrinsicSum Q b e c)
    (hi : rc_count Q e o i) (id' : IntrinsicSum Q i d n)
    (old : BCnV Q e o d c i u) (new : BCnV Q e o d c n v) :
    ∃ j l m p q r s k, IntrinsicSum Q i e j ∧ IntrinsicSum Q n e l ∧
      IntrinsicSum Q l e m ∧ CountDivision Q e o c j p r ∧
      CountDivision Q e o c m q s ∧ IntrinsicSum Q p q k ∧ IntrinsicSum Q u k v := by
  obtain ⟨j,A,C,ij,atI,atJ,Cu⟩ := old
  obtain ⟨l,U,W,nl,atN,atL,Wv⟩ := new
  have plus := (an_group w).reversible.toProbeSum.total
  have hc := rc_succ (rc_succ hd db) bc
  have nc := roc_live w (rc_succ hd db) bc
  have hl := rc_succ (count_add w hi hd id') nl
  obtain ⟨m,lm⟩ := plus l e
  have ic := az_rotate w (az_rotate w id' db nl) bc lm
  obtain ⟨B,base⟩ := (bk_at_data w (ba_ones w) hi).1 c hc nc
  obtain ⟨R,atM⟩ := (bk_at_data w (ba_ones w) (rc_succ hl lm)).1 c hc nc
  have Aj := bsp_shift w hd nd hi id' ij atI atN
  have Bj := bsp_shift w hc nc hi ic ij base atM
  obtain ⟨p,r,divP,Bp⟩ := bsp_quotient w hc nc hi ij base atJ
  obtain ⟨q,s,divQ,Wq⟩ := bsp_quotient w hc nc hl lm atL atM
  obtain ⟨k,pq⟩ := plus p q
  obtain ⟨h,pu⟩ := plus p u
  have Rh := bp_swap w (az_rotate w Bp pu Cu) Aj Bj
  exact ⟨j,l,m,p,q,r,s,k,ij,nl,lm,divP,divQ,pq,
    az_rotate w (an_swap w pu) pq (az_difference w Rh Wv Wq)⟩

/-- In the division of i + 1 the scaled quotient differs from i
    by one less the remainder. Its magnitude fits the spacing. -/
theorem bcn_v_quotient (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (bc : IntrinsicSum Q b e c)
    (ij : IntrinsicSum Q i e j) (div : CountDivision Q e o c j p r)
    (dc : am_mul Q e o d c a) (ap : am_mul Q e o a p x)
    (di : am_mul Q e o d i y) : BCnGap Q e o x y a := by
  obtain ⟨_,hr,⟨l,hl,nl,rl⟩,q,cp,qr⟩ := div
  have rb := bqh_back w bc ⟨l,hl,rl⟩ (fun eq =>
    read_no_back w ⟨l,hl,nl,rl⟩ ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩)
  obtain ⟨v,iv⟩ := (an_group w).reversible.onto i q
  have vr := an_swap w (az_difference w qr ij iv)
  have box := bq_box_diff w (be_self w (count_one w)) ⟨r,hr,rb,.inl am_refl⟩
    vr (an_swap w bc)
  exact bcn_gap_scale w ⟨v,iv,box⟩ (be_self w hd) (bhc_assoc w dc cp ap) di dc

/-- Twice the triangle increases by d i + d (n + 1) on this shift. -/
theorem bcn_v_triangle (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (hi : rc_count Q e o i)
    (id' : IntrinsicSum Q i d n) (nl : IntrinsicSum Q n e l)
    (old : BCnT Q e o i u) (new : BCnT Q e o n v)
    (uu : IntrinsicSum Q u u x) (vv : IntrinsicSum Q v v y)
    (di : am_mul Q e o d i r) (dl : am_mul Q e o d l s)
    (rs : IntrinsicSum Q r s z) : IntrinsicSum Q x z y := by
  have grp := an_group w
  have hn := count_add w hi hd id'
  obtain ⟨A,_,ii⟩ := cd_mul w hi hi
  obtain ⟨B,_,ni⟩ := cd_mul w hn hi
  obtain ⟨C,_,dn⟩ := cd_mul w hd hn
  obtain ⟨E,_,nn⟩ := cd_mul w hn hn
  obtain ⟨g,rC⟩ := grp.reversible.toProbeSum.total r C
  have Ar := ad_right w grp id' ii di ni
  have BC := ad_right w grp id' (aq_comm w ni (cd_axis w hi)) dn nn
  have Cd := ag_distrib w nl dn (am_one_right w (cd_axis w hd)) dl
  exact bp_grid w (az_rotate w Ar rC BC) id' (ba_triangle_double w nn new vv)
    (ba_triangle_double w ii old uu) (defect_assoc w rC Cd rs)

#print axioms bcn_v_rise
#print axioms bcn_v_quotient
#print axioms bcn_v_triangle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

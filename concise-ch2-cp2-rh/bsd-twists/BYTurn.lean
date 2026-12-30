import BYFit
import BYMeet
import BYPartner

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

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- A physical chord determines its slope on the recovered rational
    rows. A second abscissa comes from the trace, before measuring
    any second ordinate. -/
theorem by_turn (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (cube : hs_cube Q e o d c) (hu : ZRational Q e o u)
    (nu : ¬ SameRow Q u o) (un : am_mul Q e o u n d)
    (left : BYChord Q e o n c u x U r m) :
    ∃ y V t R v, BYChord Q e o n c u y V t m ∧ ¬ SameRow Q x y ∧
      am_mul Q e o r t k ∧ am_mul Q e o m m R ∧ am_mul Q e o u v R ∧
      ∀ C, HVSequence Q e o i p C → ∀ s a b, Aligned Q e s →
        Aligned Q e a → ¬ SameRow Q a o → Aligned Q e b → ¬ SameRow Q b o →
        (BMFit Q e o C s a b x y r t v ↔ BSDOrderOne Q o C s) := by
  obtain ⟨rx,xr,nr,_,_,_,pt,ur,mt⟩ := id left
  have rn := zr_whole w (.inl (rc_succ (count_one w) two))
  have rt := zr_mul w hu (zr_add w rx rn xr) ur
  have hm := bp_div w rt pt.2.1 (aq_live w ur nu nr) (aq_comm w mt (zr_axis w rt))
  obtain ⟨R,mm,_⟩ := am_total w (zr_axis w hm) m
  obtain ⟨v,uv⟩ := by_div w (zr_axis w hu) nu R
  obtain ⟨T,read,_⟩ := bp_read w kc lc hi hp pn two en rx
  have rv := by_slope w kc lc hi hp pn two en cube hu nu un left mm uv read
  obtain ⟨y,t,B,ry,yt,nt,ne,prod,second,tv⟩ :=
    by_partner w kc lc hi hp pn two en nn qj rx xr nr rv read
  obtain ⟨V,right⟩ := by_meet w kc lc hi hp pn two en cube hu un ry yt nt second tv hm mm uv
  refine ⟨y,V,t,R,v,right,ne,prod,mm,uv,?_⟩
  intro C seq s a b rs ra na rb nb
  have fit := by_fit (v:=v) w kc lc hi hp pn two en seq cube hu nu un left right ne mm rs ra na rb nb
  exact ⟨fun yes => (fit.mp yes).1,fun order => fit.mpr ⟨order,uv⟩⟩

/-- The normalized abscissa need not first occur on the original
    curve. Its product of distance and trace supplies a scale. -/
theorem by_cover (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (eight : hs_cube Q e o n E) (hx : rc_count Q e o x) :
    ∃ b u d c r m U, hs_cube Q e o x b ∧ IntrinsicSum Q b E u ∧
      rc_count Q e o d ∧ ¬ SameRow Q d o ∧ am_mul Q e o u n d ∧ hs_cube Q e o d c ∧
      BYChord Q e o n c u x U r m := by
  have grp := an_group w
  have hn := rc_succ (count_one w) two
  have nn := ri_two_live w two
  have rx := zr_whole w (.inl hx)
  obtain ⟨b,cubex,_⟩ := denominator_cube w (zr_axis w rx)
  obtain ⟨_,xx,xb⟩ := id cubex
  have hb := count_mul w hx (count_mul w hx hx xx) xb
  obtain ⟨_,n2,n3⟩ := id eight
  have hE := count_mul w hn (count_mul w hn hn n2) n3
  have nE : ¬ SameRow Q E o := fun h => nn ((hs_cube_zero w eight).mp h)
  obtain ⟨r,xr⟩ := grp.reversible.toProbeSum.total x n
  have hr := count_add w hx hn xr
  have nr := fun ro => nn (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hn)
    ((ag_rows w am_refl am_refl ro).mp xr)).2
  obtain ⟨m,read,single⟩ := bp_read w kc lc hi hp pn two en rx
  have hm := (single m read).2.1
  obtain ⟨a,ea,trace⟩ := id read
  obtain ⟨z,aa,_⟩ := am_total w (az_diff_axis w am_unit (zr_axis w rx) ea) a
  have qz := (hj_trace w kc lc hi hp pn aa en).mp trace
  obtain ⟨u,rm,_⟩ := am_total w (cd_axis w hr) m
  have bE := bsd_factor w two (an_swap w en) eight ea xr cubex aa qz rm
  have hu := count_add w hb hE bE
  have nu := fun uo => nE (ro_proper w (roc_nonnegative w hb) (roc_nonnegative w hE)
    ((ag_rows w am_refl am_refl uo).mp bE)).2
  obtain ⟨d,hd,un⟩ := cd_mul w hu hn
  obtain ⟨c,cube,_⟩ := denominator_cube w (cd_axis w hd)
  obtain ⟨v,rv⟩ := by_div w (cd_axis w hr) nr m
  obtain ⟨R,mm,_⟩ := am_total w (zr_axis w hm) m
  have uv := am_compose w (aq_comm w rm (zr_axis w hm)) rv mm
  obtain ⟨U,hit⟩ := by_meet w kc lc hi hp pn two en cube (zr_whole w (.inl hu)) un
    rx xr nr read rv hm mm uv
  exact ⟨b,u,d,c,r,m,U,cubex,bE,hd,aq_live w un nu nn,un,cube,hit⟩

#print axioms by_turn
#print axioms by_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import BCuSecantGap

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
variable {g h A B C U V R S T W : X}

/-- The square gap on a line is (u−x)m(y+v). Only the forward
    implication needs the two abscissas to be distinct. -/
theorem bcu_quot_test (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (pt : BUPoint Q e o A B x y) (ru : ZRational Q e o u) (rv : ZRational Q e o v)
    (lx : BPLineAt Q e o o m d x y) (lu : BPLineAt Q e o o m d u v)
    (form : BCuQuot Q e o A x u h) (yv : IntrinsicSum Q y v r) :
    (¬ SameRow Q x u → BUPoint Q e o A B u v → am_mul Q e o m r h) ∧
    (am_mul Q e o m r h → BUPoint Q e o A B u v) := by
  have grp := an_group w
  obtain ⟨U,p,R,H,Y,cubeX,Ax,Up,RB,yy,yo⟩ := pt.2.2
  obtain ⟨z,err,_⟩ := bu_clear w hA hB ru rv
  obtain ⟨V,q,S,K,Z,cubeU,Au,Vq,SB,vv,vz⟩ := id err
  obtain ⟨g,xg⟩ := grp.reversible.onto x u
  obtain ⟨j,yj⟩ := grp.reversible.onto y v
  have rg := zr_axis w (zr_sub w ru pt.1 xg)
  have mg := bp_line_gap w lx lu xg yj
  have gm := aq_comm w mg rg
  obtain ⟨W,gh,_⟩ := am_total w rg h
  have RS := bcu_quot_gap w cubeX cubeU Ax Au Up Vq form xg gh
  have HW := bp_sum w (an_swap w RB) (an_swap w SB) RS
  have YW := (ag_rows w (am_rev ((rc_add_zero w am_refl).mp yo)) am_refl am_refl).mp HW
  constructor
  · intro ne other
    have ng := fun go' => ne ((rc_add_zero w go').mp xg)
    have ZK := (rc_add_zero w (bu_error_unique w err other.2.2 am_refl am_refl)).mp vz
    obtain ⟨_,jr,_⟩ := am_total w (zr_axis w (zr_sub w rv pt.2.1 yj)) r
    obtain ⟨_,mr,_⟩ := am_total w (ad_axis w mg) r
    have eq := grp.cancel (bp_square_gap w yy vv yv yj jr) YW ZK
    exact am_move w mr am_refl am_refl ((am_cancel w ng (bhc_assoc w gm mr jr) gh).mpr eq)
  intro mr
  have ZK := grp.single (bp_square_gap w yy vv yv yj (am_compose w gm mr gh)) YW
  exact ⟨ru,rv,V,q,S,K,Z,cubeU,Au,Vq,SB,vv,(rc_add_zero w am_refl).mpr ZK⟩

/-- Once x+u+z=m², replacing u by z has the same effect on the
    divided difference and on m times the sum of ordinates. -/
theorem bcu_quot_switch (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (pt : BUPoint Q e o A B x y) (other : BUPoint Q e o A B u v)
    (ne : ¬ SameRow Q x u)
    (lx : BPLineAt Q e o o m d x y) (lu : BPLineAt Q e o o m d u v)
    (lz : BPLineAt Q e o o m d z t) (rz : ZRational Q e o z)
    (xu : IntrinsicSum Q x u l) (sum : IntrinsicSum Q l z r) (mm : am_mul Q e o m m r)
    (new : BCuQuot Q e o A x z k) (yt : IntrinsicSum Q y t s) :
    am_mul Q e o m s k := by
  have grp := an_group w
  obtain ⟨h,form⟩ := bcu_quot w (zr_axis w pt.1) (zr_axis w other.1) A
  obtain ⟨a,yv⟩ := grp.reversible.toProbeSum.total y v
  have ma := (bcu_quot_test w hA hB pt other.1 other.2.1 lx lu form yv).1 ne other
  obtain ⟨g,ug⟩ := grp.reversible.onto u z
  obtain ⟨b,vb⟩ := grp.reversible.onto v t
  have mg := bp_line_gap w lu lz ug vb
  obtain ⟨_,mb,_⟩ := am_total w (ad_axis w mm) b
  obtain ⟨_,ms,_⟩ := am_total w (ad_axis w mm) s
  have gr := aq_comm w (am_compose w mm mg mb) (zr_axis w (zr_sub w rz other.1 ug))
  have step := bcu_quot_step w form new xu sum ug gr
  have same := grp.single (ag_distrib w (bp_sum w yv yt vb) ma mb ms) step
  exact am_move w ms am_refl am_refl same

#print axioms bcu_quot_test
#print axioms bcu_quot_switch
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

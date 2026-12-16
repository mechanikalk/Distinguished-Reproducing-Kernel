import ReturnArithmeticCentral
import ReturnArithmeticNegation

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n : X}

theorem az_rotate (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a b x) (bc : IntrinsicSum Q b c y)
    (xc : IntrinsicSum Q x c z) : IntrinsicSum Q a y z := by
  have g := an_group w
  obtain ⟨u,au⟩ := g.reversible.total a y
  exact (ag_rows w am_refl am_refl (g.assoc ab bc xc au)).mpr au

/-- For the four terms of a product of sums, group the two off-diagonal
    entries together while keeping the same representative of the total. -/
theorem az_expand (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a b c) (xy : IntrinsicSum Q x y z) (cz : am_mul Q e o c z t)
    (ax : am_mul Q e o a x i) (ay : am_mul Q e o a y p)
    (bx : am_mul Q e o b x s) (by' : am_mul Q e o b y j)
    (ps : IntrinsicSum Q p s r) (ir : IntrinsicSum Q i r u) : IntrinsicSum Q u j t := by
  have g := an_group w
  obtain ⟨v,az,_⟩ := am_total w (ad_axis w ax) z
  obtain ⟨l,bz,_⟩ := am_total w (ad_axis w bx) z
  have ip := ag_distrib w xy ax ay az
  have sj := ag_distrib w xy bx by' bz
  have vl := ad_right w g ab az bz cz
  obtain ⟨m,vs⟩ := g.reversible.total v s
  obtain ⟨n,mj⟩ := g.reversible.total m j
  exact (ag_rows w (g.assoc ip ps vs ir) am_refl (g.assoc vs sj mj vl)).mp mj

theorem az_norm (w : rw_marked Q e o f M D P)
    (star : am_star Q e o a b) (ab : am_mul Q e o a b c) : am_mul Q e o b a c := by
  obtain ⟨d,ba,_⟩ := am_total w (am_star_axis w (am_star_rev w star)) a
  apply am_move w ba am_refl am_refl
  rcases star with ⟨ao,bo⟩|⟨H,J,h,ea,be⟩
  · exact am_trans ((am_zero w ba).mpr (.inl bo)) (am_rev ((am_zero w ab).mpr (.inl ao)))
  exact am_rev (az_normal_mul w (am_exact w h) ea be ab ba)

theorem az_exchange (w : rw_marked Q e o f M D P)
    (ia : am_mul Q e o i a x) (ai : am_mul Q e o a i x)
    (ab : am_mul Q e o a b c) (ib : am_mul Q e o i b y) (ic : am_mul Q e o i c z) :
    am_mul Q e o a y z := by
  obtain ⟨u,ay,_⟩ := am_total w (ad_axis w ab) y
  exact am_move w ay am_refl am_refl
    (am_congr w (am_compose w ai ib ay) (am_compose w ia ab ic) am_refl am_refl)


/-- Expand normality of a sum and cancel the common diagonal terms. -/
theorem az_mixed (w : rw_marked Q e o f M D P)
    (add : ∀ {a b c x y z}, am_star Q e o a x → am_star Q e o b y →
      IntrinsicSum Q a b c → IntrinsicSum Q x y z → am_star Q e o c z)
    (sa : am_star Q e o a x) (sb : am_star Q e o b y)
    (ay : am_mul Q e o a y p) (ya : am_mul Q e o y a q)
    (xb : am_mul Q e o x b r) (bx : am_mul Q e o b x s)
    (ps : IntrinsicSum Q p s t) : IntrinsicSum Q q r t := by
  have g := an_group w
  obtain ⟨c,ab⟩ := g.reversible.total a b
  obtain ⟨z,xy⟩ := g.reversible.total x y
  have sc := add sa sb ab xy
  obtain ⟨l,cz,_⟩ := am_total w (am_star_axis w sc) z
  obtain ⟨i,ax,_⟩ := am_total w (am_star_axis w sa) x
  obtain ⟨j,by',_⟩ := am_total w (am_star_axis w sb) y
  obtain ⟨n,qr⟩ := g.reversible.total q r
  obtain ⟨u,it⟩ := g.reversible.total i t
  obtain ⟨v,iv⟩ := g.reversible.total i n
  have uj := az_expand w ab xy cz ax ay bx by' ps it
  have vj := az_expand w xy ab (az_norm w sc cz) (az_norm w sa ax) xb ya
    (az_norm w sb by') (an_swap w qr) iv
  have uv := g.cancel (an_swap w uj) (an_swap w vj) am_refl
  exact (ag_rows w am_refl am_refl (g.cancel it iv uv)).mpr qr

/-- A difference d with q+d=p also satisfies s+d=r when p+s=q+r. -/
theorem az_difference (w : rw_marked Q e o f M D P)
    (ps : IntrinsicSum Q p s t) (qr : IntrinsicSum Q q r t)
    (qd : IntrinsicSum Q q d p) : IntrinsicSum Q s d r := by
  have g := an_group w
  obtain ⟨x,ds⟩ := g.reversible.total d s
  have qx := az_rotate w qd ds ps
  exact (ag_rows w am_refl am_refl (g.cancel qx qr am_refl)).mp (an_swap w ds)

theorem az_diff_axis (w : rw_marked Q e o f M D P)
    (aq : Aligned Q e q) (ap : Aligned Q e p) (qd : IntrinsicSum Q q d p) :
    Aligned Q e d := by
  have g := an_group w
  have qp : Same Q f q p := fun t rt =>
    ⟨fun h => ((rs_line w g.origin _).mpr aq t rt h).elim,
      fun h => ((rs_line w g.origin _).mpr ap t rt h).elim⟩
  have od := g.reversible.back (af_live w) (g.reversible.zero g.origin q).2 qd qp
  exact (rs_line w g.origin _).mp (fun t rt h => g.origin t ((od t rt).mpr h))


/-- Replace a by i·a and its adjoint by j·a*, where i and j are
    the two central phase readings. The two cross terms now carry
    different scalar coefficients. -/
theorem az_scaled (w : rw_marked Q e o f M D P)
    (add : ∀ {a b c x y z}, am_star Q e o a x → am_star Q e o b y →
      IntrinsicSum Q a b c → IntrinsicSum Q x y z → am_star Q e o c z)
    (h : sc_pair Q P T) (ei : P e i) (je : T j e)
    (sa : am_star Q e o a x) (sb : am_star Q e o b y)
    (ay : am_mul Q e o a y p) (ya : am_mul Q e o y a q)
    (xb : am_mul Q e o x b r) (bx : am_mul Q e o b x s)
    (ip : am_mul Q e o i p u) (iq : am_mul Q e o i q v)
    (jr : am_mul Q e o j r k) (js : am_mul Q e o j s l)
    (ul : IntrinsicSum Q u l t) : IntrinsicSum Q v k t := by
  have star : am_star Q e o i j := .inr ⟨_,_,pmv_of h,ei,je⟩
  have ri := ad_axis w ip
  have rj := ad_axis w jr
  obtain ⟨c,ia,_⟩ := am_total w ri a
  obtain ⟨z,jx,_⟩ := am_total w rj x
  obtain ⟨z',xj',_⟩ := am_total w (ad_axis w xb) j
  have xj := am_move w xj' am_refl am_refl (am_rev (az_other_centre w h je jx xj'))
  have sc := am_anti w star sa ia xj
  obtain ⟨m,iy,_⟩ := am_total w ri y
  obtain ⟨m',yi',_⟩ := am_total w (ad_axis w ya) i
  have yi := am_move w yi' am_refl am_refl (am_rev (az_centre w ei iy yi'))
  obtain ⟨n,jb,_⟩ := am_total w rj b
  obtain ⟨n',bj',_⟩ := am_total w (ad_axis w bx) j
  have bj := am_move w bj' am_refl am_refl (am_rev (az_other_centre w h je jb bj'))
  exact az_mixed w add sc sb (am_compose w ia ay ip) (az_exchange w iy yi ya ia iq)
    (am_compose w jx xb jr) (az_exchange w jb bj bx jx js) ul


/-- Both cyclic tests force commutativity on the scalar axis. The
    commutator has the same product with both phase readings, so the
    separation theorem forces it to be the zero row. -/
theorem az_commute (w : rw_marked Q e o f M D P)
    (add : ∀ {a b c x y z}, am_star Q e o a x → am_star Q e o b y →
      IntrinsicSum Q a b c → IntrinsicSum Q x y z → am_star Q e o c z)
    (ab : am_mul Q e o a b c) (ba : am_mul Q e o b a d) : SameRow Q c d := by
  have g := an_group w
  have aa := ad_axis w ab
  have bb := ad_axis w ba
  obtain ⟨x,ax,sa,_⟩ := am_star_total w aa
  obtain ⟨y,ay,_,sy,_⟩ := am_star_total w bb
  obtain ⟨r,xy,_⟩ := am_total w ax y
  obtain ⟨s,yx,_⟩ := am_total w ay x
  obtain ⟨m,cs⟩ := g.reversible.total c s
  have dr := az_mixed w add sa sy ab ba xy yx cs
  obtain ⟨n,dn⟩ := g.reversible.onto d c
  have sn := az_difference w cs dr dn
  have an := az_diff_axis w (am_closed w ba aa) (am_closed w ab bb) dn
  obtain ⟨T,i,j,p,ei,je,ne⟩ := w.2.2.2.2.2.2.2.1
  have h := am_exact w p
  have ai := h.1.aligned ei
  have aj := (rb_shift_back (sc_swap w.1 h)).1.aligned je
  obtain ⟨u,ic,_⟩ := am_total w ai c
  obtain ⟨v,id',_⟩ := am_total w ai d
  obtain ⟨k,jr,_⟩ := am_total w aj r
  obtain ⟨l,js,_⟩ := am_total w aj s
  obtain ⟨t,ul⟩ := g.reversible.total u l
  have vk := az_scaled w add h ei je sa sy ab ba xy yx ic id' jr js ul
  obtain ⟨b',ib,_⟩ := am_total w ai n
  obtain ⟨c',jc,_⟩ := am_total w aj n
  have lb := az_difference w ul vk (ag_distrib w dn id' ib ic)
  have lc := ag_distrib w sn js jc jr
  have zero := (az_separate w h ei je ne an ib jc).mp (g.cancel lb lc am_refl)
  exact g.single ((ag_rows w am_refl zero am_refl).mp dn) (g.reversible.zero g.origin d).2


/-- At any input, including one off the scalar axis, the two orders
    of scalar action give the same row. -/
theorem az_actions (w : rw_marked Q e o f M D P)
    (add : ∀ {a b c x y z}, am_star Q e o a x → am_star Q e o b y →
      IntrinsicSum Q a b c → IntrinsicSum Q x y z → am_star Q e o c z)
    (ax : am_mul Q e o a x y) (by' : am_mul Q e o b y u)
    (bx : am_mul Q e o b x z) (az : am_mul Q e o a z v) : SameRow Q u v := by
  obtain ⟨c,ab,_⟩ := am_total w (ad_axis w ax) b
  obtain ⟨d,ba,_⟩ := am_total w (ad_axis w bx) a
  exact am_congr w (am_compose w ba ax by') (am_compose w ab bx az)
    (az_commute w add ba ab) am_refl

#print axioms az_rotate
#print axioms az_expand
#print axioms az_norm
#print axioms az_exchange
#print axioms az_mixed
#print axioms az_difference
#print axioms az_diff_axis
#print axioms az_scaled
#print axioms az_commute
#print axioms az_actions
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

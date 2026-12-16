import CoordModels
import ReturnOrderCounting
import ReturnHalfThermal
import ReturnResidualAdjoint
import ReturnArithmeticBridge
import ReturnEntryPairing

/-! Exact balances, growth and the doubled unit. See trq_return and trq_examples.
    This file compiles over the preceding development. -/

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

variable {p q r s n g : X}

/- 1. The motion, the orbit and two counting tests -/

/-- The next positive row y satisfies y^4 = x d. -/
def trq_move (Q : X → X → Prop) (e o d x y : X) :=
  ro_positive Q e o x ∧ ro_positive Q e o y ∧
    ∃ a b, cq_cube Q e o y a ∧ am_mul Q e o y a b ∧ am_mul Q e o x d b

/-- All names between the unit and d inclusive on the fixed line. -/
def tr_band (Q : X → X → Prop) (e o d x : X) :=
  ro_positive Q e o x ∧ (¬ ro_less Q e o x e) ∧ ¬ ro_less Q e o d x

def trq_orbit (Q : X → X → Prop) (e o d x : X) :=
  ∀ S : X → Prop, (∀ a, SameRow Q a e → S a) →
    (∀ a b, S a → trq_move Q e o d a b → S b) → S x

def tr_marks (Q : X → X → Prop) (e o : X) :=
  ∀ a, ro_positive Q e o a → ∃ n, rc_count Q e o n ∧ ro_less Q e o a n

def tr_free (Q : X → X → Prop) (e o : X) :=
  ¬ ∃ b, cq_upper Q e o (rc_count Q e o) b

/- 2. Order and arithmetic on positive contact rows -/

theorem trq_two (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d) :
    ro_positive Q e o d := ro_rise w (ro_unit w).1 (ro_unit w) ee

theorem trq_rise (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d) :
    ro_less Q e o e d := ⟨e,ro_unit w,ee⟩

theorem trq_irrefl (w : rw_marked Q e o f M D P) (x : X) : ¬ ro_less Q e o x x :=
  fun l => ro_strict w l am_refl

theorem trq_total (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y) :
    ro_less Q e o x y ∨ ¬ ro_less Q e o x y := by
  rcases ro_total w (ro_self w px.1) (ro_self w py.1) with r|l|g
  · exact .inr (fun h => ro_strict w h r)
  · exact .inl l
  exact .inr (ro_reverse w g)

theorem trq_split (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y) (h : ¬ ro_less Q e o y x) :
    SameRow Q x y ∨ ro_less Q e o x y := by
  rcases ro_total w (ro_self w px.1) (ro_self w py.1) with r|l|g
  · exact .inl r
  · exact .inr l
  exact False.elim (h g)

theorem trq_above (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (sy : am_star Q e o y y) (h : ¬ ro_less Q e o y x) :
    ro_positive Q e o y := by
  rcases ro_total w (ro_self w px.1) sy with r|l|g
  · exact ro_pos_transfer w px r
  · exact (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp px) l)
  exact False.elim (h g)

theorem trq_lt_le (w : rw_marked Q e o f M D P)
    (py : ro_positive Q e o y) (pz : ro_positive Q e o z)
    (l : ro_less Q e o x y) (h : ¬ ro_less Q e o z y) : ro_less Q e o x z := by
  rcases trq_split w py pz h with r|g
  · exact ro_lt_rows w l am_refl r
  exact ro_trans w l g

theorem trq_le_lt (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y)
    (h : ¬ ro_less Q e o y x) (l : ro_less Q e o y z) : ro_less Q e o x z := by
  rcases trq_split w px py h with r|g
  · exact ro_lt_rows w l (am_rev r) am_refl
  exact ro_trans w g l

theorem trq_ratio (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y) :
    ∃ z, ro_positive Q e o z ∧ am_mul Q e o x z y := by
  obtain ⟨a,ra,ha,_,xa,_,_⟩ := am_inverse w (cq_axis w px) px.2
  obtain ⟨z,az,_⟩ := am_total w ra y
  have xz : am_mul Q e o x z y := by
    obtain ⟨u,m,_⟩ := am_total w (cq_axis w px) z
    exact am_move w m am_refl am_refl (am_rev (am_assoc w xa az am_one_left m))
  have pa : ro_positive Q e o a :=
    ⟨ro_quot w px.1 (ro_unit w).1 px.2 (ah_reverse w ra xa),ha⟩
  exact ⟨z,ro_times w pa py az,xz⟩

/-- Each step contributes its own positive difference. -/
def trq_gap (Q : X → X → Prop) (e o d a : X) :=
  ∃ x y, trq_orbit Q e o d x ∧ trq_move Q e o d x y ∧ IntrinsicSum Q x a y

def trq_fine (Q : X → X → Prop) (e o d : X) :=
  ∀ b, ro_positive Q e o b → ∃ a, trq_gap Q e o d a ∧ ro_less Q e o a b

def trq_approach (Q : X → X → Prop) (e o d s : X) :=
  cq_upper Q e o (trq_orbit Q e o d) s ∧
  ∀ b, am_star Q e o b b → ro_less Q e o b s → ∃ x, trq_orbit Q e o d x ∧ ro_less Q e o b x

theorem trq_first : trq_orbit Q e o d e := fun _ z _ => z _ am_refl

theorem trq_push (h : trq_orbit Q e o d x) (m : trq_move Q e o d x y) :
    trq_orbit Q e o d y := fun _ z step => step x y (h _ z step) m

theorem trq_induct (h : trq_orbit Q e o d x) (S : X → Prop)
    (init : ∀ a, SameRow Q a e → S a)
    (step : ∀ a b, trq_orbit Q e o d a → S a → trq_move Q e o d a b → S b) : S x :=
  (h (fun a => trq_orbit Q e o d a ∧ S a)
    (fun _ r => ⟨fun _ z _ => z _ r,init _ r⟩)
    (fun _ _ p m => ⟨trq_push p.1 m,step _ _ p.1 p.2 m⟩)).2

/- 3. Order automorphism and fixed points -/

/-- Two positive square roots suffice to take a step. -/
theorem trm_next (w : rw_marked Q e o f M D P)
    (pd : ro_positive Q e o d) (px : ro_positive Q e o x) :
    ∃ y, trq_move Q e o d x y := by
  obtain ⟨v,xd,_⟩ := am_total w (cq_axis w px) d
  obtain ⟨t,pt,tt⟩ := cq_sqrt w (ro_times w px pd xd)
  obtain ⟨y,py,yy⟩ := cq_sqrt w pt
  obtain ⟨b,yt,_⟩ := am_total w (cq_axis w py) t
  obtain ⟨z,yb,_⟩ := am_total w (cq_axis w py) b
  have yv := am_move w yb am_refl am_refl (am_rev (am_assoc w yy yt tt yb))
  exact ⟨y,px,py,b,v,⟨t,yy,yt⟩,yv,xd⟩

/-- The predecessor of y is y⁴/d on the same positive line. -/
theorem trm_onto (w : rw_marked Q e o f M D P)
    (pd : ro_positive Q e o d) (py : ro_positive Q e o y) :
    ∃ x, trq_move Q e o d x y := by
  obtain ⟨a,ya⟩ := cq_eval w py
  obtain ⟨b,yb,_⟩ := am_total w (cq_axis w py) a
  have pb := ro_times w py (cq_pos w py ya) yb
  obtain ⟨i,_,_,_,_,id',_⟩ := am_inverse w (cq_axis w pd) pd.2
  obtain ⟨x,bi,_⟩ := am_total w (cq_axis w pb) i
  have xd := am_compose w bi id' (am_one_right w (cq_axis w pb))
  exact ⟨x,⟨ro_quot w pd.1 pb.1 pd.2 xd,
    fun r => pb.2 ((am_zero w xd).mpr (.inl r))⟩,py,a,b,ya,yb,xd⟩

theorem trm_four_eq (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y)
    (h : cq_cube Q e o x a) (k : cq_cube Q e o y b)
    (xa : am_mul Q e o x a u) (yb : am_mul Q e o y b v) :
    SameRow Q u v ↔ SameRow Q x y := by
  refine ⟨?_,fun r => am_congr w xa yb r (cq_agree w h k r)⟩
  intro uv
  rcases ro_total w (ro_self w px.1) (ro_self w py.1) with r|lt|gt
  · exact r
  · exact False.elim (ro_strict w ((cq_four_lt w px py h k xa yb).mpr lt) uv)
  exact False.elim (ro_strict w ((cq_four_lt w py px k h yb xa).mpr gt) (am_rev uv))

theorem trm_order (w : rw_marked Q e o f M D P)
    (pd : ro_positive Q e o d) (xu : trq_move Q e o d x u) (yv : trq_move Q e o d y v) :
    ro_less Q e o x y ↔ ro_less Q e o u v := by
  obtain ⟨_,pu,_,_,hu,ua,xd⟩ := xu
  obtain ⟨_,pv,_,_,hv,vb,yd⟩ := yv
  have rd := cq_axis w pd
  exact (ro_dilate w pd (ah_reverse w rd xd) (ah_reverse w rd yd)).trans
    (cq_four_lt w pu pv hu hv ua vb)

theorem trm_rows (w : rw_marked Q e o f M D P)
    (pd : ro_positive Q e o d) (xu : trq_move Q e o d x u) (yv : trq_move Q e o d y v) :
    SameRow Q x y ↔ SameRow Q u v := by
  obtain ⟨_,pu,_,_,hu,ua,xd⟩ := xu
  obtain ⟨_,pv,_,_,hv,vb,yd⟩ := yv
  have rd := cq_axis w pd
  exact (am_cancel w pd.2 (ah_reverse w rd xd) (ah_reverse w rd yd)).trans
    (trm_four_eq w pu pv hu hv ua vb)

/-- The three possible comparisons with the next row are decided
    by the position of the current cube relative to the target. -/
theorem trm_sign (w : rw_marked Q e o f M D P)
    (_pd : ro_positive Q e o d) (xy : trq_move Q e o d x y) (xa : cq_cube Q e o x a) :
    (ro_less Q e o x y ↔ ro_less Q e o a d) ∧
    (ro_less Q e o y x ↔ ro_less Q e o d a) ∧
    (SameRow Q x y ↔ SameRow Q a d) := by
  obtain ⟨px,py,_,_,yb,yv,xd⟩ := xy
  obtain ⟨u,xu,_⟩ := am_total w (cq_axis w px) a
  exact ⟨(cq_four_lt w px py xa yb xu yv).symm.trans (ro_dilate w px xu xd).symm,
    (cq_four_lt w py px yb xa yv xu).symm.trans (ro_dilate w px xd xu).symm,
    (trm_four_eq w px py xa yb xu yv).symm.trans (am_cancel w px.2 xu xd).symm⟩

/- 4. Comparing two products after a simultaneous step -/

/-- Simultaneously moving two factors multiplies the two targets. -/
theorem trm_pair (w : rw_marked Q e o f M D P)
    (xu : trq_move Q e o d x u) (yv : trq_move Q e o g y v)
    (xy : am_mul Q e o x y a) (uv : am_mul Q e o u v b) (dg : am_mul Q e o d g c) :
    trq_move Q e o c a b := by
  obtain ⟨px,pu,i,j,⟨k,uu,uk⟩,ui,xd⟩ := xu
  obtain ⟨py,pv,l,m,⟨n,vv,vn⟩,vl,yg⟩ := yv
  have pa := ro_times w px py xy
  have pb := ro_times w pu pv uv
  obtain ⟨p,kn,_⟩ := am_total w (cq_axis w (ro_times w pu pu uu)) n
  obtain ⟨q,il,_⟩ := am_total w (cq_axis w (ro_times w pu (ro_times w pu pu uu) uk)) l
  obtain ⟨r,jm,_⟩ := am_total w (am_closed w xd (ad_axis w dg)) m
  exact ⟨pa,pb,q,r,⟨p,rr_square_product w uu vv uv kn,aq_quad w uk vn uv kn il⟩,
    aq_quad w ui vl uv il jm,aq_quad w xd yg xy dg jm⟩


/-- With two inputs moving under the same target d, their product
    takes one step under d². All auxiliary products are row readings. -/
theorem trm_product (w : rw_marked Q e o f M D P)
    (xu : trq_move Q e o d x u) (yv : trq_move Q e o d y v)
    (xy : am_mul Q e o x y a) (uv : am_mul Q e o u v b) (dd : am_mul Q e o d d c) :
    trq_move Q e o c a b := trm_pair w xu yv xy uv dd

/-- All four positions move simultaneously. Product comparison includes
    cross multiplication of two positive ratios. -/
theorem trm_cross (w : rw_marked Q e o f M D P)
    (pd : ro_positive Q e o d)
    (xu : trq_move Q e o d x u) (yv : trq_move Q e o d y v)
    (zr : trq_move Q e o d z r) (ts : trq_move Q e o d t s)
    (xy : am_mul Q e o x y a) (zt : am_mul Q e o z t b)
    (uv : am_mul Q e o u v i) (rs : am_mul Q e o r s j) :
    (SameRow Q a b ↔ SameRow Q i j) ∧ (ro_less Q e o a b ↔ ro_less Q e o i j) := by
  obtain ⟨_,dd,_⟩ := am_total w (cq_axis w pd) d
  have sq := ro_times w pd pd dd
  have ai := trm_product w xu yv xy uv dd
  have bj := trm_product w zr ts zt rs dd
  exact ⟨trm_rows w sq ai bj,trm_order w sq ai bj⟩

/- 5. Opposite unit column cells -/

/-- Two opposite inputs in the unit columns. The shifts are tested
    as row sums, without choosing subtraction or inverse functions. -/
def trm_cell (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (x a b : X) :=
  ∃ t u, IntrinsicSum Q e t x ∧ IntrinsicSum Q u t o ∧ K t e a ∧ L u e b

/-- The ratio uses one compact reading and the other partner reading. -/
def trm_ratio (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (x y z : X) :=
  ∃ a b c d, trm_cell Q e o K L x a b ∧ trm_cell Q e o K L y c d ∧ am_mul Q e o a d z

theorem trm_axes (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (et : IntrinsicSum Q e t x) (ut : IntrinsicSum Q u t o) :
    Aligned Q e t ∧ Aligned Q e u := by
  obtain ⟨_,ra,_,only⟩ := ah_subtract w (cq_axis w px) am_unit
  have rt := am_along ra (am_rev (only _ (an_swap w et)))
  obtain ⟨_,rb,_,pin⟩ := ah_subtract w (am_null w) rt
  exact ⟨rt,am_along rb (am_rev (pin _ ut))⟩

theorem trm_inv_pos (w : rw_marked Q e o f M D P)
    (pa : ro_positive Q e o a) (ab : am_mul Q e o a b e) : ro_positive Q e o b := by
  obtain ⟨c,rc,nc,_,ac,_,pin,_⟩ := am_inverse w (cq_axis w pa) pa.2
  exact ro_pos_transfer w ⟨ro_quot w pa.1 (ro_unit w).1 pa.2 (ah_reverse w rc ac),nc⟩
    (am_rev (pin _ ab))

/-- For every pair of opposite input names in these positions the
    two columns give a cube and its genuine multiplicative inverse. -/
theorem trm_at (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L)
    (px : ro_positive Q e o x) (et : IntrinsicSum Q e t x) (ut : IntrinsicSum Q u t o) :
    K t e a ∧ L u e b ↔ cq_cube Q e o x a ∧ am_mul Q e o a b e := by
  obtain ⟨rt,ru⟩ := trm_axes w px et ut
  have k := pz_at (a:=a) w read rt
  have l := ((tl_formula w).mp read).2 u e b
  constructor
  · rintro ⟨ka,lb⟩
    have shifted := k.mp ka
    obtain ⟨v,bv,xv⟩ := cq_eval w px
    have va := ac_shift_unique w (show ac_shift Q e o t v from ⟨x,bv,et,xv⟩) shifted am_refl
    have xa : cq_cube Q e o x a := ⟨bv,xv.1,am_move w xv.2 am_refl am_refl va⟩
    have pa := cq_pos w px xa
    obtain ⟨c,_,_,_,ac,_,_⟩ := am_inverse w (cq_axis w pa) pa.2
    have uc : ac_partner Q e o u e c := ⟨u,t,a,ap_scalar w ru,ut,shifted,.inr ac⟩
    exact ⟨xa,am_move w ac am_refl (ac_partner_unique w uc (l.mp lb)) am_refl⟩
  rintro ⟨⟨v,xx,xv⟩,ab⟩
  have shifted : ac_shift Q e o t a := ⟨x,v,et,xx,xv⟩
  exact ⟨k.mpr shifted,l.mpr ⟨u,t,a,ap_scalar w ru,ut,shifted,.inr ab⟩⟩

theorem trm_cell_iff (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L)
    (px : ro_positive Q e o x) :
    trm_cell Q e o K L x a b ↔ cq_cube Q e o x a ∧ am_mul Q e o a b e := by
  constructor
  · rintro ⟨_,_,et,ut,p⟩
    exact (trm_at w read px et ut).mp p
  intro h
  obtain ⟨t,rt,te,_⟩ := ah_subtract w (cq_axis w px) am_unit
  obtain ⟨u,_,ut,_⟩ := ah_subtract w (am_null w) rt
  have et := an_swap w te
  exact ⟨t,u,et,ut,(trm_at w read px et ut).mpr h⟩

theorem trm_cell_total (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L)
    (px : ro_positive Q e o x) : ∃ a b, trm_cell Q e o K L x a b := by
  obtain ⟨a,xa⟩ := cq_eval w px
  have pa := cq_pos w px xa
  obtain ⟨b,_,_,_,ab,_⟩ := am_inverse w (cq_axis w pa) pa.2
  exact ⟨a,b,(trm_cell_iff w read px).mpr ⟨xa,ab⟩⟩

theorem trm_cell_unique (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L)
    (px : ro_positive Q e o x) (h : trm_cell Q e o K L x a b) (k : trm_cell Q e o K L x c d) :
    SameRow Q a c ∧ SameRow Q b d := by
  obtain ⟨xa,ab⟩ := (trm_cell_iff w read px).mp h
  obtain ⟨xc,cd⟩ := (trm_cell_iff w read px).mp k
  have ac := cq_agree w xa xc am_refl
  exact ⟨ac,(am_cancel w (cq_pos w px xa).2 ab (am_move w cd (am_rev ac) am_refl am_refl)).mpr am_refl⟩

theorem trm_ratio_total (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (px : ro_positive Q e o x) (py : ro_positive Q e o y) :
    ∃ z, trm_ratio Q e o K L x y z := by
  obtain ⟨a,b,h⟩ := trm_cell_total w read px
  obtain ⟨c,d,k⟩ := trm_cell_total w read py
  obtain ⟨z,az,_⟩ := am_total w (cq_axis w (cq_pos w px ((trm_cell_iff w read px).mp h).1)) d
  exact ⟨z,a,b,c,d,h,k,az⟩

theorem trm_ratio_unique (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y)
    (h : trm_ratio Q e o K L x y a) (k : trm_ratio Q e o K L x y b) : SameRow Q a b := by
  obtain ⟨_,_,_,_,hx,hy,m⟩ := h
  obtain ⟨_,_,_,_,kx,ky,n⟩ := k
  exact am_congr w m n (trm_cell_unique w read px hx kx).1 (trm_cell_unique w read py hy ky).2

/- 6. The fourth root law for observable ratios -/

/-- The two actual column entries give a positive ratio z satisfying
    y³ z = x³. The denominator is nonzero by positivity of y. -/
theorem trm_ratio_law (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y) (h : trm_ratio Q e o K L x y z) :
    ro_positive Q e o z ∧ ∃ a c, cq_cube Q e o x a ∧ cq_cube Q e o y c ∧ am_mul Q e o c z a := by
  obtain ⟨a,_,c,_,kx,ky,ad⟩ := h
  have xa := ((trm_cell_iff w read px).mp kx).1
  obtain ⟨yc,cd⟩ := (trm_cell_iff w read py).mp ky
  have pa := cq_pos w px xa
  have pc := cq_pos w py yc
  exact ⟨ro_times w pa (trm_inv_pos w pc cd) ad,a,c,xa,yc,
    raq_cross w ad cd (am_one_right w (cq_axis w pa))⟩

theorem trm_cube_move (w : rw_marked Q e o f M D P)
    (xu : trq_move Q e o d x u)
    (xa : cq_cube Q e o x a) (ub : cq_cube Q e o u b) (dc : cq_cube Q e o d c) :
    trq_move Q e o c a b := by
  obtain ⟨_,xx,xi⟩ := xa
  obtain ⟨_,uu,uj⟩ := ub
  obtain ⟨_,dd,dk⟩ := dc
  exact trm_pair w xu (trm_product w xu xu xx uu dd) xi uj dk

theorem trm_name (w : rw_marked Q e o f M D P)
    (xu : trq_move Q e o d x u) (r : SameRow Q u v) : trq_move Q e o d x v := by
  obtain ⟨px,pu,a,b,⟨c,uu,uc⟩,ua,xd⟩ := xu
  exact ⟨px,ro_pos_transfer w pu r,a,b,
    ⟨c,am_move w uu r r am_refl,am_move w uc r am_refl am_refl⟩,
    am_move w ua r am_refl am_refl,xd⟩

/-- A simultaneous step with any common positive target cancels that
    target from the ratio. The new reading is the old one's fourth root. -/
theorem trm_ratio_move (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (pd : ro_positive Q e o d)
    (xu : trq_move Q e o d x u) (yv : trq_move Q e o d y v)
    (xy : trm_ratio Q e o K L x y a) (uv : trm_ratio Q e o K L u v i) :
    trq_move Q e o e a i := by
  obtain ⟨pa,p,q,xp,yq,qa⟩ := trm_ratio_law w read xu.1 yv.1 xy
  obtain ⟨_,r,s,ur,vs,si⟩ := trm_ratio_law w read xu.2.1 yv.2.1 uv
  obtain ⟨c,dc⟩ := cq_eval w pd
  have pc := cq_pos w pd dc
  have ps := cq_pos w yv.2.1 vs
  have pr := trm_cube_move w xu xp ur dc
  have qs := trm_cube_move w yv yq vs dc
  obtain ⟨j,aj⟩ := trm_next w (ro_unit w) pa
  obtain ⟨l,sj,_⟩ := am_total w (cq_axis w ps) j
  have pl := trm_pair w qs aj qa sj (am_one_right w (cq_axis w pc))
  have lr := (trm_rows w pc pl pr).mp am_refl
  exact trm_name w aj ((am_cancel w ps.2 sj si).mpr lr)

/-- Both orders and equality are read on simultaneous pairs of actual
    table outputs. All four input labels move under the same target. -/
theorem trm_compare (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (pd : ro_positive Q e o d)
    (xu : trq_move Q e o d x u) (yv : trq_move Q e o d y v)
    (zr : trq_move Q e o d z r) (ts : trq_move Q e o d t s)
    (xy : trm_ratio Q e o K L x y a) (zt : trm_ratio Q e o K L z t b)
    (uv : trm_ratio Q e o K L u v i) (rs : trm_ratio Q e o K L r s j) :
    (SameRow Q a b ↔ SameRow Q i j) ∧ (ro_less Q e o a b ↔ ro_less Q e o i j) := by
  have ai := trm_ratio_move w read pd xu yv xy uv
  have bj := trm_ratio_move w read pd zr ts zt rs
  exact ⟨trm_rows w (ro_unit w) ai bj,trm_order w (ro_unit w) ai bj⟩

/- 7. The strictly increasing orbit and necessary fixed point -/

/-- The first strict step is propagated by order preservation. -/
theorem trq_grow (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (h : trq_orbit Q e o d x) :
    ro_positive Q e o x ∧ (¬ ro_less Q e o x e) ∧
      ∀ y, trq_move Q e o d x y → ro_less Q e o x y := by
  have pd := trq_two w ee
  have pe := ro_unit w
  obtain ⟨v,ev⟩ := trm_next w pd pe
  have lt := (trm_sign w pd ev cq_one).1.mpr (trq_rise w ee)
  refine h (fun a => ro_positive Q e o a ∧ (¬ ro_less Q e o a e) ∧
    ∀ b, trq_move Q e o d a b → ro_less Q e o a b) ?_ ?_
  · intro a r
    exact ⟨ro_pos_transfer w pe (am_rev r),fun l => ro_strict w l r,fun _ ab =>
      ro_lt_rows w lt (am_rev r) ((trm_rows w pd ev ab).mp (am_rev r))⟩
  rintro a b ⟨pa,na,t⟩ ab
  have l := t b ab
  exact ⟨ab.2.1,ro_reverse w (trq_le_lt w pe pa na l),fun _ bc => (trm_order w pd ab bc).mp l⟩

theorem trq_under (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (h : trq_orbit Q e o d x) (xa : cq_cube Q e o x a) : ro_less Q e o a d := by
  have u := trq_grow w ee h
  obtain ⟨y,xy⟩ := trm_next w (trq_two w ee) u.1
  exact (trm_sign w (trq_two w ee) xy xa).1.mp (u.2.2 _ xy)

theorem trq_inside (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (h : trq_orbit Q e o d x) : ro_less Q e o x d := by
  obtain ⟨px,n,_⟩ := trq_grow w ee h
  rcases trq_split w (ro_unit w) px n with r|l
  · exact ro_lt_rows w (trq_rise w ee) r am_refl
  obtain ⟨a,xa⟩ := cq_eval w px
  exact ro_trans w ((cq_grow w px xa).1 l) (trq_under w ee h xa)

theorem trq_band (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (h : trq_orbit Q e o d x) : tr_band Q e o d x :=
  ⟨(trq_grow w ee h).1,(trq_grow w ee h).2.1,ro_reverse w (trq_inside w ee h)⟩

theorem trq_cut (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (h : trq_orbit Q e o d x) : cq_cut Q e o d x := by
  have px := (trq_grow w ee h).1
  obtain ⟨a,xa⟩ := cq_eval w px
  exact ⟨px,a,xa,ro_reverse w (trq_under w ee h xa)⟩

theorem trq_gap_pos (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (h : trq_gap Q e o d a) : ro_positive Q e o a := by
  obtain ⟨x,y,hx,xy,xa⟩ := h
  have lt := (trq_grow w ee hx).2.2 _ xy
  exact (ro_pos_iff w).mpr ((ro_translate w ((an_group w).reversible.zero (ra_origin w) x).2 xa).mpr lt)

/-- The orbit is bounded above. A least bound has to be fixed, since
    both the update and its inverse carry upper bounds to upper bounds. -/
theorem trq_limit (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (h : cq_lub Q e o (trq_orbit Q e o d) s) :
    ro_positive Q e o s ∧ cq_cube Q e o s d := by
  have pd := trq_two w ee
  have ps := trq_above w (ro_unit w) h.1.1 (h.1.2 _ trq_first)
  obtain ⟨u,su⟩ := trm_next w pd ps
  obtain ⟨t,ts⟩ := trm_onto w pd ps
  have pu : cq_upper Q e o (trq_orbit Q e o d) u := by
    refine ⟨ro_self w su.2.1.1,?_⟩
    intro x hx l
    obtain ⟨y,xy⟩ := trm_next w pd (trq_grow w ee hx).1
    have uy := ro_trans w l ((trq_grow w ee hx).2.2 _ xy)
    exact h.1.2 _ hx ((trm_order w pd su xy).mpr uy)
  have pt : cq_upper Q e o (trq_orbit Q e o d) t := by
    refine ⟨ro_self w ts.1.1,?_⟩
    intro x hx l
    obtain ⟨y,xy⟩ := trm_next w pd (trq_grow w ee hx).1
    exact h.1.2 _ (trq_push hx xy) ((trm_order w pd ts xy).mp l)
  obtain ⟨a,_,sa,ab,sb⟩ := su.2.2
  have eq : SameRow Q s u := by
    rcases trq_split w ps su.2.1 (h.2 _ pu) with r|l
    · exact r
    exact False.elim (h.2 _ pt ((trm_order w pd ts su).mpr l))
  obtain ⟨z,uz,ut⟩ := sa
  have ss := am_move w uz (am_rev eq) (am_rev eq) am_refl
  have sz := am_move w ut (am_rev eq) am_refl am_refl
  have ad := (am_cancel w ps.2 (am_move w ab (am_rev eq) am_refl am_refl) sb).mpr am_refl
  exact ⟨ps,z,ss,am_move w sz am_refl am_refl ad⟩

/- 8. Two bounds for changes of separation -/

/-- Non-strict comparison on positive rows, with no choice of representatives. -/
theorem tre_le_trans (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y)
    (xy : ¬ ro_less Q e o y x) (yz : ¬ ro_less Q e o z y) : ¬ ro_less Q e o z x := by
  intro zx
  rcases ro_total w (ro_self w px.1) (ro_self w py.1) with r|lt|gt
  · exact yz (ro_lt_rows w zx am_refl r)
  · exact yz (ro_trans w zx lt)
  exact xy gt

theorem tre_sum_le (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y) (pa : ro_positive Q e o a)
    (xa : ¬ ro_less Q e o a x) (yb : ¬ ro_less Q e o b y)
    (xy : IntrinsicSum Q x y u) (ab : IntrinsicSum Q a b v) : ¬ ro_less Q e o v u := by
  obtain ⟨t,ay⟩ := (an_group w).reversible.total a y
  exact tre_le_trans w (ro_rise w px.1 py xy) (ro_rise w pa.1 py ay)
    (fun h => xa ((ro_translate w (an_swap w ay) (an_swap w xy)).mpr h))
    (fun h => yb ((ro_translate w ab ay).mpr h))

theorem tre_mul_le (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y) (pa : ro_positive Q e o a)
    (xa : ¬ ro_less Q e o a x) (yb : ¬ ro_less Q e o b y)
    (xy : am_mul Q e o x y u) (ab : am_mul Q e o a b v) : ¬ ro_less Q e o v u := by
  obtain ⟨t,ay,_⟩ := am_total w (cq_axis w pa) y
  have ry := cq_axis w py
  exact tre_le_trans w (ro_times w px py xy) (ro_times w pa py ay)
    (fun h => xa ((ro_dilate w py (ah_reverse w ry ay) (ah_reverse w ry xy)).mpr h))
    (fun h => yb ((ro_dilate w pa ab ay).mpr h))

/-- If v=u+b, then v²=u²+(u+v)b. -/
theorem tre_square (w : rw_marked Q e o f M D P)
    (ub : IntrinsicSum Q u b v) (uv : IntrinsicSum Q u v s)
    (uu : am_mul Q e o u u x) (vv : am_mul Q e o v v y)
    (sb : am_mul Q e o s b t) : IntrinsicSum Q x t y := by
  obtain ⟨h,uh,_⟩ := am_total w (ad_axis w uu) b
  obtain ⟨j,vj,_⟩ := am_total w (ad_axis w vv) b
  obtain ⟨k,uk,_⟩ := am_total w (ad_axis w uu) v
  exact az_rotate w (ag_distrib w ub uu uh uk)
    (ad_right w (an_group w) uv uh vj sb)
    (ag_distrib w ub (ah_reverse w (ad_axis w vv) uk) vj vv)

/-- Reassociate the four factors of a step without changing its output name. -/
theorem tre_four (w : rw_marked Q e o f M D P)
    (pd : ro_positive Q e o d) (xu : trq_move Q e o d x u) (uu : am_mul Q e o u u l) :
    ∃ h, am_mul Q e o l l h ∧ am_mul Q e o d x h := by
  obtain ⟨_,_,a,h,⟨r,ur,ua⟩,uh,xh⟩ := xu
  have la := am_move w ua am_refl (am_congr w ur uu am_refl am_refl) am_refl
  exact ⟨h,am_compose w uu la uh,ah_reverse w (cq_axis w pd) xh⟩

/-- Difference of fourth powers in the direction required by the update.
    With s=u+v and t=u²+v² this gives (t s)b=d a. -/
theorem tre_factor (w : rw_marked Q e o f M D P)
    (pd : ro_positive Q e o d) (xu : trq_move Q e o d x u) (yv : trq_move Q e o d y v)
    (xa : IntrinsicSum Q x a y) (ub : IntrinsicSum Q u b v)
    (uu : am_mul Q e o u u l) (vv : am_mul Q e o v v k)
    (uv : IntrinsicSum Q u v s) (lk : IntrinsicSum Q l k t)
    (ts : am_mul Q e o t s m) (da : am_mul Q e o d a p) :
    am_mul Q e o m b p := by
  obtain ⟨i,li,xi⟩ := tre_four w pd xu uu
  obtain ⟨j,kj,yj⟩ := tre_four w pd yv vv
  obtain ⟨g,sg,_⟩ := am_total w (an_sum_axis w (ad_axis w uu) (ad_axis w vv) uv) b
  obtain ⟨z,tz,_⟩ := am_total w (ad_axis w ts) g
  have iz := tre_square w (tre_square w ub uv uu vv sg) lk li kj tz
  have zp := (an_group w).cancel iz (ag_distrib w xa xi da yj) am_refl
  exact am_compose w ts sg (am_move w tz am_refl am_refl zp)

/-- On the closed band [1,2] the product of the two factors lies between
    2² and 2⁵. No analytic estimate is used. -/
theorem tre_range (w : rw_marked Q e o f M D P)
    (ee : IntrinsicSum Q e e d) (bu : tr_band Q e o d u) (bv : tr_band Q e o d v)
    (uu : am_mul Q e o u u l) (vv : am_mul Q e o v v k)
    (uv : IntrinsicSum Q u v s) (lk : IntrinsicSum Q l k t)
    (ts : am_mul Q e o t s m)
    (dd : am_mul Q e o d d q) (dq : am_mul Q e o d q r) (rq : am_mul Q e o r q g) :
    (¬ ro_less Q e o m q) ∧ ¬ ro_less Q e o g m := by
  have pe := ro_unit w
  have pd := ro_rise w pe.1 pe ee
  have pq := ro_times w pd pd dd
  have pr := ro_times w pd pq dq
  have pl := ro_times w bu.1 bu.1 uu
  have pk := ro_times w bv.1 bv.1 vv
  have ps := ro_rise w bu.1.1 bv.1 uv
  have pt := ro_rise w pl.1 pk lk
  have dl := tre_mul_le w pe pe bu.1 bu.2.1 bu.2.1 am_one_left uu
  have dk := tre_mul_le w pe pe bv.1 bv.2.1 bv.2.1 am_one_left vv
  have lq := tre_mul_le w bu.1 bu.1 pd bu.2.2 bu.2.2 uu dd
  have kq := tre_mul_le w bv.1 bv.1 pd bv.2.2 bv.2.2 vv dd
  have ds := tre_sum_le w pe pe bu.1 bu.2.1 bv.2.1 ee uv
  have dt := tre_sum_le w pe pe pl dl dk ee lk
  have sq := tre_sum_le w bu.1 bv.1 pd bu.2.2 bv.2.2 uv
    (ad_right w (an_group w) ee am_one_left am_one_left dd)
  have tr := tre_sum_le w pl pk pq lq kq lk
    (ad_right w (an_group w) ee am_one_left am_one_left dq)
  exact ⟨tre_mul_le w pd pd pt dt ds dd ts,tre_mul_le w pt ps pr tr sq ts rq⟩

/-- The output difference b satisfies 2b ≤ a ≤ 16b. The upper
    multiplier is written using the recovered product alone. -/
theorem tre_ratio (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (xu : trq_move Q e o d x u) (yv : trq_move Q e o d y v)
    (bu : tr_band Q e o d u) (bv : tr_band Q e o d v)
    (b1 : ro_positive Q e o b) (xa : IntrinsicSum Q x a y) (ub : IntrinsicSum Q u b v)
    (dd : am_mul Q e o d d q) (qq : am_mul Q e o q q n)
    (db : am_mul Q e o d b i) (nb : am_mul Q e o n b j) :
    (¬ ro_less Q e o a i) ∧ ¬ ro_less Q e o j a := by
  have pd := ro_rise w (ro_unit w).1 (ro_unit w) ee
  have rd := cq_axis w pd
  have rb := cq_axis w b1
  obtain ⟨l,uu,_⟩ := am_total w (cq_axis w bu.1) u
  obtain ⟨k,vv,_⟩ := am_total w (cq_axis w bv.1) v
  obtain ⟨s,uv⟩ := (an_group w).reversible.total u v
  obtain ⟨t,lk⟩ := (an_group w).reversible.total l k
  have pt := ro_rise w (ro_times w bu.1 bu.1 uu).1 (ro_times w bv.1 bv.1 vv) lk
  obtain ⟨m,ts,_⟩ := am_total w (cq_axis w pt) s
  obtain ⟨r,dq,_⟩ := am_total w rd q
  obtain ⟨g,dn,_⟩ := am_total w rd n
  have rq := am_compose w dq qq dn
  obtain ⟨lo,hi⟩ := tre_range w ee bu bv uu vv uv lk ts dd dq rq
  obtain ⟨p,da,_⟩ := am_total w rd a
  have bp := ah_reverse w rb (tre_factor w pd xu yv xa ub uu vv uv lk ts da)
  obtain ⟨h,di,_⟩ := am_total w rd i
  obtain ⟨z,dj,_⟩ := am_total w rd j
  have bh := ah_reverse w rb (am_compose w dd db di)
  have bz := ah_reverse w rb (am_compose w dn nb dj)
  exact ⟨fun ai => lo ((ro_dilate w b1 bp bh).mpr ((ro_dilate w pd da di).mp ai)),
    fun ja => hi ((ro_dilate w b1 bz bp).mpr ((ro_dilate w pd dj da).mp ja))⟩

theorem tre_half (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (xu : trq_move Q e o d x u) (yv : trq_move Q e o d y v)
    (bu : tr_band Q e o d u) (bv : tr_band Q e o d v)
    (_a1 : ro_positive Q e o a) (b1 : ro_positive Q e o b)
    (xa : IntrinsicSum Q x a y) (ub : IntrinsicSum Q u b v) :
    (∀ r, IntrinsicSum Q b b r → ¬ ro_less Q e o a r) ∧
      ∃ n t, rc_count Q e o n ∧ am_mul Q e o n b t ∧ ¬ ro_less Q e o t a := by
  have cd := rc_succ (rc_one w) ee
  obtain ⟨q,dd,_⟩ := am_total w (rc_axis w cd) d
  have cq := rc_mul w cd cd dd
  obtain ⟨n,qq,_⟩ := am_total w (rc_axis w cq) q
  have cn := rc_mul w cq cq qq
  obtain ⟨i,db,_⟩ := am_total w (rc_axis w cd) b
  obtain ⟨j,nb,_⟩ := am_total w (rc_axis w cn) b
  obtain ⟨lo,hi⟩ := tre_ratio w ee xu yv bu bv b1 xa ub dd qq db nb
  have bbi := ad_right w (an_group w) ee am_one_left am_one_left db
  exact ⟨fun _ bbr ar => lo (ro_lt_rows w ar am_refl ((an_group w).single bbr bbi)),
    n,j,cn,nb,hi⟩

theorem tre_bound (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (xu : trq_move Q e o d x u) (yv : trq_move Q e o d y v)
    (bu : tr_band Q e o d u) (bv : tr_band Q e o d v)
    (a1 : ro_positive Q e o a) (b1 : ro_positive Q e o b)
    (xa : IntrinsicSum Q x a y) (ub : IntrinsicSum Q u b v) :
    (¬ ro_less Q e o a b) ∧
      ∃ n t, rc_count Q e o n ∧ am_mul Q e o n b t ∧ ¬ ro_less Q e o t a := by
  obtain ⟨lo,hi⟩ := tre_half w ee xu yv bu bv a1 b1 xa ub
  obtain ⟨r,br⟩ := (an_group w).reversible.total b b
  exact ⟨fun ab => lo _ br (ro_trans w ab ⟨b,b1,br⟩),hi⟩

/- 9. Iterating the lower estimate -/

/-- A positive lower bound on a multiple forces the counting multiplier
    itself to be positive. This handles the zero mark constructively. -/
theorem tre_positive (w : rw_marked Q e o f M D P)
    (pg : ro_positive Q e o g) (pa : ro_positive Q e o a)
    (cn : rc_count Q e o n) (na : am_mul Q e o n a t)
    (lo : ¬ ro_less Q e o t g) : ro_positive Q e o n ∧ ro_positive Q e o t := by
  have sq := roc_nonnegative w cn
  have pt := trq_above w pg (ro_self w (ro_product w sq pa.1 na)) lo
  exact ⟨⟨sq,fun r => pt.2 ((am_zero w na).mpr (.inl r))⟩,pt⟩

/-- A counting multiple of every successive difference reaches the first
    difference. Each step composes the preceding multiplier with the
    one provided by the two-sided estimate. -/
theorem tre_lower (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (ev : trq_move Q e o d e v) (eg : IntrinsicSum Q e g v)
    (h : trq_gap Q e o d a) :
    ∃ n t, rc_count Q e o n ∧ am_mul Q e o n a t ∧ ¬ ro_less Q e o t g := by
  obtain ⟨x,y,hx,xy,xa⟩ := h
  have pg := trq_gap_pos w ee ⟨e,v,trq_first,ev,eg⟩
  have aux := trq_induct hx (fun i => ∀ j b, trq_move Q e o d i j → IntrinsicSum Q i b j →
      ∃ n t, rc_count Q e o n ∧ am_mul Q e o n b t ∧ ¬ ro_less Q e o t g)
  refine aux ?_ ?_ y a xy xa
  · intro i ie j b ij ib
    have jv := (trm_rows w (trq_two w ee) ij ev).mp ie
    have bg := (an_group w).cancel ((ag_rows w ie am_refl jv).mp ib) eg am_refl
    exact ⟨e,b,rc_one w,am_one_left,fun l => ro_strict w l bg⟩
  intro i j hi ih ij k b jk jb
  have hj := trq_push hi ij
  obtain ⟨c,pc,ic⟩ := (trq_grow w ee hi).2.2 _ ij
  obtain ⟨n,t,cn,nc,lo⟩ := ih j c ij ic
  have pb := trq_gap_pos w ee ⟨j,k,hj,jk,jb⟩
  obtain ⟨_,m,r,cm,mb,cr⟩ := tre_bound w ee ij jk (trq_band w ee hj)
    (trq_band w ee (trq_push hj jk)) pc pb ic jb
  obtain ⟨pn,pt⟩ := tre_positive w pg pc cn nc lo
  obtain ⟨u,nm,_⟩ := am_total w (cq_axis w pn) m
  obtain ⟨z,nr,_⟩ := am_total w (cq_axis w pn) r
  exact ⟨u,z,rc_mul w cn cm nm,am_compose w nm mb nr,
    tre_le_trans w pg pt lo (fun l => cr ((ro_dilate w pn nr nc).mpr l))⟩

/-- For each positive target, a single positive tolerance suffices.
    A step smaller than this tolerance exhibits a larger counting row. -/
theorem tre_counts (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (pb : ro_positive Q e o b) :
    ∃ δ, ro_positive Q e o δ ∧ ∀ a, trq_gap Q e o d a → ro_less Q e o a δ →
      ∃ n, rc_count Q e o n ∧ ro_less Q e o b n := by
  obtain ⟨v,ev⟩ := trm_next w (trq_two w ee) (ro_unit w)
  obtain ⟨g,pg,eg⟩ := (trq_grow w ee trq_first).2.2 _ ev
  obtain ⟨δ,pos,bd⟩ := trq_ratio w pb pg
  refine ⟨δ,pos,?_⟩
  intro a h ad
  obtain ⟨n,t,cn,na,lo⟩ := tre_lower w ee ev eg h
  have pa := trq_gap_pos w ee h
  have pt := (tre_positive w pg pa cn na lo).2
  obtain ⟨u,ba,_⟩ := am_total w (cq_axis w pb) a
  have ug := (ro_dilate w pb ba bd).mp ad
  have ra := cq_axis w pa
  exact ⟨n,cn,(ro_dilate w pa (ah_reverse w ra ba) (ah_reverse w ra na)).mpr
    (trq_lt_le w pg pt ug lo)⟩

/- 10. Walking in increments and decreasing an upper bound -/

/-- This negative formulation does not extract a particular step. -/
def trq_thin (Q : X → X → Prop) (e o d : X) :=
  ¬ ∃ b, ro_positive Q e o b ∧ ∀ a, trq_gap Q e o d a → ¬ ro_less Q e o a b

/-- Either a step is already small or the distance travelled exceeds
    the current multiple of the proposed lower bound. -/
theorem trq_walk (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (pa : ro_positive Q e o a) (hn : rc_count Q e o n) :
    (∃ b, trq_gap Q e o d b ∧ ro_less Q e o b a) ∨
      ∃ x t, trq_orbit Q e o d x ∧ am_mul Q e o a n t ∧ ro_less Q e o t x := by
  have ra := cq_axis w pa
  refine hn (fun m => (∃ b, trq_gap Q e o d b ∧ ro_less Q e o b a) ∨
    ∃ x t, trq_orbit Q e o d x ∧ am_mul Q e o a m t ∧ ro_less Q e o t x) ?_ ?_
  · intro m r
    exact .inr ⟨e,o,trq_first,am_move w (am_zero_right w ra) am_refl (am_rev r) am_refl,
      (ro_pos_iff w).mp (ro_unit w)⟩
  rintro m k (done|⟨x,t,hx,mt,tx⟩) step
  · exact .inl done
  obtain ⟨px,_,grow⟩ := trq_grow w ee hx
  obtain ⟨y,xy⟩ := trm_next w (trq_two w ee) px
  obtain ⟨b,pb,xb⟩ := grow y xy
  rcases trq_total w pb pa with l|h
  · exact .inl ⟨b,⟨x,y,hx,xy,xb⟩,l⟩
  obtain ⟨u,ta⟩ := (an_group w).reversible.total t a
  obtain ⟨z,xa⟩ := (an_group w).reversible.total x a
  have uz := (ro_translate w (an_swap w ta) (an_swap w xa)).mp tx
  have yz : ¬ ro_less Q e o y z := fun l => h ((ro_translate w xb xa).mpr l)
  exact .inr ⟨y,u,trq_push hx xy,(rc_mul_step w step mt).mpr ta,
    trq_lt_le w (ro_rise w px.1 pa xa) xy.2.1 uz yz⟩

theorem trq_drive (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (pa : ro_positive Q e o a) :
    ∃ b, ro_positive Q e o b ∧ ∀ n, rc_count Q e o n → ro_less Q e o b n →
      ∃ t, trq_gap Q e o d t ∧ ro_less Q e o t a := by
  obtain ⟨b,pb,ab⟩ := trq_ratio w pa (trq_two w ee)
  refine ⟨b,pb,?_⟩
  intro n hn l
  rcases trq_walk w ee pa hn with done|⟨x,t,hx,m,tx⟩
  · exact done
  exact False.elim (ro_reverse w ((ro_dilate w pa ab m).mp l)
    (ro_trans w tx (trq_inside w ee hx)))

theorem trq_marks_fine (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (unb : tr_marks Q e o) : trq_fine Q e o d := by
  intro a pa
  obtain ⟨b,pb,h⟩ := trq_drive w ee pa
  obtain ⟨n,hn,l⟩ := unb b pb
  exact h n hn l

theorem trq_free_thin (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (unb : tr_free Q e o) : trq_thin Q e o d := by
  rintro ⟨a,pa,bound⟩
  obtain ⟨b,pb,h⟩ := trq_drive w ee pa
  apply unb
  refine ⟨b,ro_self w pb.1,?_⟩
  intro n hn l
  obtain ⟨t,ht,lt⟩ := h n hn l
  exact bound _ ht lt

theorem trq_approx_lub (h : trq_approach Q e o d s) :
    cq_lub Q e o (trq_orbit Q e o d) s := by
  refine ⟨h.1,?_⟩
  intro b cap lt
  obtain ⟨x,hx,bx⟩ := h.2 _ cap.1 lt
  exact cap.2 x hx bx

/-- Moving an upper bound down by a proposed gap tests whether any
    iterate lies above the smaller bound. -/
theorem trq_drop (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (u : cq_upper Q e o (trq_orbit Q e o d) s)
    (pa : ro_positive Q e o a) :
    ∃ b, am_star Q e o b b ∧ ro_less Q e o b s ∧
      (∀ x, trq_orbit Q e o d x → ro_less Q e o b x →
      ∃ t, trq_gap Q e o d t ∧ ro_less Q e o t a) := by
  obtain ⟨b,ab⟩ := (an_group w).reversible.onto a s
  have ba := an_swap w ab
  refine ⟨b,ro_difference w (ro_self w pa.1) u.1 ab,⟨a,pa,ba⟩,?_⟩
  intro x hx bx
  obtain ⟨px,_,grow⟩ := trq_grow w ee hx
  obtain ⟨y,xy⟩ := trm_next w (trq_two w ee) px
  obtain ⟨t,_,xt⟩ := grow _ xy
  obtain ⟨z,xa⟩ := (an_group w).reversible.total x a
  have sz := (ro_translate w ab (an_swap w xa)).mp bx
  have ps := trq_above w (ro_unit w) u.1 (u.2 _ trq_first)
  have yz := trq_le_lt w xy.2.1 ps (u.2 _ (trq_push hx xy)) sz
  exact ⟨t,⟨x,y,hx,xy,xt⟩,(ro_translate w xt xa).mpr yz⟩

theorem trq_lub_thin (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (h : cq_lub Q e o (trq_orbit Q e o d) s) : trq_thin Q e o d := by
  rintro ⟨a,pa,lb⟩
  obtain ⟨b,sb,bs,drop⟩ := trq_drop w ee h.1 pa
  apply h.2 b _ bs
  refine ⟨sb,?_⟩
  intro x hx bx
  obtain ⟨t,ht,l⟩ := drop _ hx bx
  exact lb t ht l

theorem trq_approx_fine (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (h : trq_approach Q e o d s) : trq_fine Q e o d := by
  intro a pa
  obtain ⟨b,sb,bs,drop⟩ := trq_drop w ee h.1 pa
  obtain ⟨x,hx,bx⟩ := h.2 _ sb bs
  exact drop x hx bx

/- 11. Arbitrarily small steps and all upper comparisons -/

theorem trq_fine_iff (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d) :
    trq_fine Q e o d ↔ tr_marks Q e o := by
  refine ⟨?_,trq_marks_fine w ee⟩
  intro fine b pb
  obtain ⟨δ,pδ,h⟩ := tre_counts w ee pb
  obtain ⟨a,ha,l⟩ := fine δ pδ
  exact h a ha l

theorem trq_thin_iff (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d) :
    trq_thin Q e o d ↔ tr_free Q e o := by
  refine ⟨?_,trq_free_thin w ee⟩
  rintro thin ⟨b,sb,upper⟩
  have pb := trq_above w (ro_unit w) sb (upper _ (rc_one w))
  obtain ⟨δ,pδ,h⟩ := tre_counts w ee pb
  apply thin
  refine ⟨δ,pδ,?_⟩
  intro a ha l
  obtain ⟨n,hn,bn⟩ := h a ha l
  exact upper _ hn bn

theorem trq_no_cap (w : rw_marked Q e o f M D P) (h : tr_marks Q e o) : tr_free Q e o := by
  rintro ⟨b,sb,upper⟩
  obtain ⟨n,hn,l⟩ := h b (trq_above w (ro_unit w) sb (upper _ (rc_one w)))
  exact upper _ hn l

/-- If x ≤ b, the increase at x is at least the increase at b.
    The two outputs need only lie between one and two. -/
theorem trq_compare_steps (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (xu : trq_move Q e o d x u) (bv : trq_move Q e o d b v)
    (bu : tr_band Q e o d u) (br : tr_band Q e o d v)
    (xg : IntrinsicSum Q x g u) (bh : IntrinsicSum Q b h v)
    (xb : ¬ ro_less Q e o b x) : ¬ ro_less Q e o g h := by
  intro gh
  have pd := trq_two w ee
  rcases trq_split w xu.1 bv.1 xb with r|l
  · have bg := (ag_rows w r am_refl ((trm_rows w pd xu bv).mp r)).mp xg
    exact trq_irrefl w v ((ro_translate w bg bh).mp gh)
  have uv := (trm_order w pd xu bv).mp l
  obtain ⟨a,pa,xa⟩ := l
  obtain ⟨c,pc,uc⟩ := uv
  obtain ⟨t,ua⟩ := (an_group w).reversible.total u a
  have bg := an_swap w (az_rotate w (an_swap w xg) xa ua)
  exact (tre_bound w ee xu bv bu br pa pc xa uc).1
    ((ro_translate w ua uc).mpr ((ro_translate w bg bh).mp gh))

/-- A point still below the cubic target provides a lower bound
    for the sizes of all steps taken from at or below that point. -/
theorem trq_barrier (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (pb : ro_positive Q e o b) (eb : ¬ ro_less Q e o b e)
    (ba : cq_cube Q e o b a) (ad : ro_less Q e o a d) :
    ∃ h, ro_positive Q e o h ∧ ∀ x y g, trq_orbit Q e o d x →
      trq_move Q e o d x y → IntrinsicSum Q x g y →
      (¬ ro_less Q e o b x) → ¬ ro_less Q e o g h := by
  have pd := trq_two w ee
  obtain ⟨v,bv⟩ := trm_next w pd pb
  have l := (trm_sign w pd bv ba).1.mpr ad
  have ev := trq_le_lt w (ro_unit w) pb eb l
  have pv := bv.2.1
  obtain ⟨z,vz⟩ := trm_next w pd pv
  obtain ⟨c,vc⟩ := cq_eval w pv
  have cd := (trm_sign w pd vz vc).1.mp ((trm_order w pd bv vz).mp l)
  have vd := ro_trans w ((cq_grow w pv vc).1 ev) cd
  have band : tr_band Q e o d v := ⟨pv,ro_reverse w ev,ro_reverse w vd⟩
  obtain ⟨h,ph,bh⟩ := l
  exact ⟨h,ph,fun _ _ _ hx xy xg =>
    trq_compare_steps w ee xy bv (trq_band w ee (trq_push hx xy)) band xg bh⟩

/-- A witness to arbitrarily small increments makes the orbit cofinal
    below the target in the strict sense, even if the target has no root. -/
theorem trq_overtake (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (fine : trq_fine Q e o d) (pb : ro_positive Q e o b)
    (ba : cq_cube Q e o b a) (ad : ro_less Q e o a d) :
    ∃ x, trq_orbit Q e o d x ∧ ro_less Q e o b x := by
  rcases trq_total w pb (ro_unit w) with lt|eb
  · exact ⟨e,trq_first,lt⟩
  obtain ⟨h,ph,t⟩ := trq_barrier w ee pb eb ba ad
  obtain ⟨g,⟨x,y,hx,xy,xg⟩,gh⟩ := fine h ph
  exact ⟨x,hx,(trq_total w pb xy.1).resolve_right (fun no => t x y g hx xy xg no gh)⟩

/-- Absence of a common mark bound is enough for exact agreement
    of the entire upper comparison profile, with no chosen witness. -/
theorem trq_profile (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (free : tr_free Q e o) :
    cq_upper Q e o (trq_orbit Q e o d) b ↔ cq_upper Q e o (cq_cut Q e o d) b := by
  refine ⟨?_,fun u => ⟨u.1,fun _ h => u.2 _ (trq_cut w ee h)⟩⟩
  intro u
  have eb := u.2 _ trq_first
  have pb := trq_above w (ro_unit w) u.1 eb
  obtain ⟨a,ba⟩ := cq_eval w pb
  apply cq_cap w (trq_two w ee) pb ba
  intro ad
  obtain ⟨h,ph,t⟩ := trq_barrier w ee pb eb ba ad
  apply trq_free_thin w ee free
  refine ⟨h,ph,?_⟩
  rintro g ⟨x,y,hx,xy,xg⟩
  exact t x y g hx xy xg (u.2 _ hx)

/- 12. Two exact criteria for limits -/

/-- A least upper bound requires two independent conclusions from the
    orbit argument. The counting rows have no upper bound and the
    particular fixed row is available. -/
theorem trq_sup_iff (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d) :
    cq_lub Q e o (trq_orbit Q e o d) s ↔
      tr_free Q e o ∧ ro_positive Q e o s ∧ cq_cube Q e o s d := by
  constructor
  · intro lub
    exact ⟨(trq_thin_iff w ee).mp (trq_lub_thin w ee lub),trq_limit w ee lub⟩
  rintro ⟨free,ps,sd⟩
  have l := (cq_lub_iff w (trq_two w ee)).mpr ⟨ps,sd⟩
  exact ⟨(trq_profile w ee free).mpr l.1,
    fun _ t => l.2 _ ((trq_profile w ee free).mp t)⟩

/-- For the version which supplies an iterate beyond every smaller
    real row the corresponding mark bound also supplies a witness. -/
theorem trq_approach_iff (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d) :
    trq_approach Q e o d s ↔
      tr_marks Q e o ∧ ro_positive Q e o s ∧ cq_cube Q e o s d := by
  constructor
  · intro h
    exact ⟨(trq_fine_iff w ee).mp (trq_approx_fine w ee h),trq_limit w ee (trq_approx_lub h)⟩
  rintro ⟨m,ps,sd⟩
  refine ⟨((trq_sup_iff w ee).mpr ⟨trq_no_cap w m,ps,sd⟩).1,?_⟩
  intro b sb bs
  rcases ro_total w sb am_star_one with r|l|g
  · obtain ⟨y,ey⟩ := trm_next w (trq_two w ee) (ro_unit w)
    exact ⟨y,trq_push trq_first ey,ro_lt_rows w ((trq_grow w ee trq_first).2.2 _ ey) (am_rev r) am_refl⟩
  · exact ⟨e,trq_first,l⟩
  have pb := trq_above w (ro_unit w) sb (ro_reverse w g)
  obtain ⟨a,ba⟩ := cq_eval w pb
  exact trq_overtake w ee (trq_marks_fine w ee m) pb ba (cq_strict w pb ps ba sd bs)

/-- A least upper bound, if present, lies strictly beyond every stage. -/
theorem trq_unreached (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (lub : cq_lub Q e o (trq_orbit Q e o d) s) (hx : trq_orbit Q e o d x) :
    ro_less Q e o x s := by
  obtain ⟨px,_,step⟩ := trq_grow w ee hx
  obtain ⟨y,xy⟩ := trm_next w (trq_two w ee) px
  exact trq_lt_le w xy.2.1 (trq_limit w ee lub).1 (step _ xy) (lub.1.2 _ (trq_push hx xy))

/-- Express the two limit criteria using either of the actual tables. -/
theorem trq_columns (w : rw_marked Q e o f M D P) (r : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) :
    ((∃ s, cq_lub Q e o (trq_orbit Q e o d) s) ↔
      tr_free Q e o ∧ ∃ x, K x e d) ∧
    ((∃ s, trq_approach Q e o d s) ↔
      tr_marks Q e o ∧ ∃ x, L x e d) ∧
    ((∃ x, K x e d) ↔ ∃ x, L x e d) := by
  have m := cq_modulus w (trq_two w ee)
  have k := (pz_column w r).trans m
  have l := (pz_partner_column w r).trans m
  refine ⟨?_,?_,k.trans l.symm⟩
  · constructor
    · rintro ⟨s,h⟩
      have t := (trq_sup_iff w ee).mp h
      exact ⟨t.1,k.mpr ⟨s,t.2⟩⟩
    rintro ⟨u,t⟩
    obtain ⟨s,h⟩ := k.mp t
    exact ⟨s,(trq_sup_iff w ee).mpr ⟨u,h⟩⟩
  constructor
  · rintro ⟨s,h⟩
    have t := (trq_approach_iff w ee).mp h
    exact ⟨t.1,l.mpr ⟨s,t.2⟩⟩
  rintro ⟨u,t⟩
  obtain ⟨s,h⟩ := l.mp t
  exact ⟨s,(trq_approach_iff w ee).mpr ⟨u,h⟩⟩

/- 13. Identities and comparisons of both readings -/

theorem trq_cube_eq (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y)
    (xa : cq_cube Q e o x a) (yb : cq_cube Q e o y b) :
    SameRow Q a b ↔ SameRow Q x y := by
  refine ⟨?_,cq_agree w xa yb⟩
  intro ab
  rcases ro_total w (ro_self w px.1) (ro_self w py.1) with r|l|g
  · exact r
  · exact False.elim (ro_strict w (cq_strict w px py xa yb l) ab)
  exact False.elim (ro_strict w (cq_strict w py px yb xa g) (am_rev ab))

/-- A step can be requested by either of two balances against the
    doubled input. The balance itself does not mention a fourth root. -/
theorem trq_balance (w : rw_marked Q e o f M D P)
    (r : Concise.ContactInput.readings Q e K L) (ee : IntrinsicSum Q e e d)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y)
    (xx : IntrinsicSum Q x x z) (cell : trm_cell Q e o K L y a b) :
    (trq_move Q e o d x y ↔ am_mul Q e o y a z) ∧
    (trq_move Q e o d x y ↔ am_mul Q e o z b y) := by
  obtain ⟨ya,ab⟩ := (trm_cell_iff w r py).mp cell
  have xd := (rc_mul_step w ee (am_one_right w (cq_axis w px))).mpr xx
  have h : trq_move Q e o d x y ↔ am_mul Q e o y a z := by
    refine ⟨?_,fun m => ⟨px,py,a,z,ya,m,xd⟩⟩
    rintro ⟨_,_,_,_,yc,m,n⟩
    exact am_move w m am_refl (cq_agree w yc ya am_refl) (am_congr w n xd am_refl am_refl)
  have rb := cq_axis w (trm_inv_pos w (cq_pos w py ya) ab)
  have rz := am_closed w xd (cq_axis w (trq_two w ee))
  refine ⟨h,h.trans ⟨?_,?_⟩⟩
  · exact fun m => am_compose w m ab (am_one_right w (cq_axis w py))
  exact fun m => am_compose w m (ah_reverse w rb ab) (am_one_right w rz)

/-- Literal equality of a ratio with its moved value is more restrictive
    than the simultaneous comparison law. It characterizes equal inputs. -/
theorem trq_ratio_fixed (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (pd : ro_positive Q e o d)
    (xu : trq_move Q e o d x u) (yv : trq_move Q e o d y v)
    (xy : trm_ratio Q e o K L x y a) (uv : trm_ratio Q e o K L u v i) :
    SameRow Q a i ↔ SameRow Q x y := by
  have ai := trm_ratio_move w read pd xu yv xy uv
  obtain ⟨pa,p,q,xp,yq,qa⟩ := trm_ratio_law w read xu.1 yv.1 xy
  obtain ⟨b,ab⟩ := cq_eval w pa
  have pq := cq_pos w yv.1 yq
  exact (trm_sign w (ro_unit w) ai ab).2.2.trans
    ((trq_cube_eq w pa (ro_unit w) ab cq_one).trans
      ((am_cancel w pq.2 qa (am_one_right w (cq_axis w pq))).trans
        (trq_cube_eq w xu.1 yv.1 xp yq)))

/-- There is strict growth of the compact reading at every step. Its
    opposite input in the other table gives a strictly smaller reciprocal. -/
theorem trq_new_values (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (ee : IntrinsicSum Q e e d)
    (hx : trq_orbit Q e o d x) (xy : trq_move Q e o d x y)
    (h : trm_cell Q e o K L x a b) (j : trm_cell Q e o K L y c t) :
    ro_less Q e o a c ∧ ro_less Q e o c d ∧ ro_less Q e o t b := by
  obtain ⟨xa,ab⟩ := (trm_cell_iff w read xy.1).mp h
  obtain ⟨yc,ct⟩ := (trm_cell_iff w read xy.2.1).mp j
  have ac := cq_strict w xy.1 xy.2.1 xa yc ((trq_grow w ee hx).2.2 _ xy)
  have pc := cq_pos w xy.2.1 yc
  have pb := trm_inv_pos w (cq_pos w xy.1 xa) ab
  obtain ⟨p,cb,_⟩ := am_total w (cq_axis w pc) b
  have rb := cq_axis w pb
  exact ⟨ac,trq_under w ee (trq_push hx xy) yc,
    (ro_dilate w pc ct cb).mpr ((ro_dilate w pb (ah_reverse w rb ab) (ah_reverse w rb cb)).mp ac)⟩

/- 14. How far the observation is from the target -/

/-- At each successor the new compact reading a has shortfall r = d − a.
    The exact relation x r = a g pins this between one and two steps. -/
theorem trq_error (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (ee : IntrinsicSum Q e e d)
    (hx : trq_orbit Q e o d x) (xy : trq_move Q e o d x y)
    (xg : IntrinsicSum Q x g y) (h : trm_cell Q e o K L y a b) :
    ∃ r t, IntrinsicSum Q a r d ∧ am_mul Q e o d g t ∧
      ro_less Q e o g r ∧ ro_less Q e o r t ∧
      ∃ u, am_mul Q e o x r u ∧ am_mul Q e o a g u := by
  have pd := trq_two w ee
  have px := xy.1
  have py := xy.2.1
  have pg := trq_gap_pos w ee ⟨x,y,hx,xy,xg⟩
  have ya := ((trm_cell_iff w read py).mp h).1
  have pa := cq_pos w py ya
  have ad := trq_under w ee (trq_push hx xy) ya
  have l := (trq_grow w ee hx).2.2 _ xy
  have ey := trq_le_lt w (ro_unit w) px (trq_band w ee hx).2.1 l
  have xa := ro_trans w l ((cq_grow w py ya).1 ey)
  obtain ⟨r,pr,ar⟩ := ad
  have ad' : ro_less Q e o a d := ⟨r,pr,ar⟩
  have rx := cq_axis w px
  have ra := cq_axis w pa
  obtain ⟨z,xd,_⟩ := am_total w rx d
  have xx := (rc_mul_step w ee (am_one_right w rx)).mp xd
  have ay := ah_reverse w ra ((trq_balance w read ee px py xx h).1.mp xy)
  obtain ⟨i,xi,_⟩ := am_total w rx a
  obtain ⟨u,xr,_⟩ := am_total w rx r
  obtain ⟨v,ag,_⟩ := am_total w ra g
  have uv := (an_group w).cancel (ag_distrib w ar xi xr xd)
    (ag_distrib w xg (ah_reverse w ra xi) ag ay) am_refl
  have au := am_move w ag am_refl am_refl (am_rev uv)
  obtain ⟨j,xj,_⟩ := am_total w rx g
  obtain ⟨t,dg,_⟩ := am_total w (cq_axis w pd) g
  have rg := cq_axis w pg
  have gu := ah_reverse w rg au
  have gr := (ro_dilate w px xj xr).mpr
    ((ro_dilate w pg (ah_reverse w rg xj) gu).mp xa)
  have ut := (ro_dilate w pg gu (ah_reverse w rg dg)).mp ad'
  have ur : ¬ ro_less Q e o u r := fun z =>
    (trq_band w ee hx).2.1 ((ro_dilate w pr (ah_reverse w (cq_axis w pr) xr)
      (am_one_right w (cq_axis w pr))).mpr z)
  exact ⟨r,t,ar,dg,gr,trq_le_lt w pr (ro_times w px pr xr) ur ut,u,xr,au⟩

/-- Every real threshold below d is exceeded by an actual observation
    on a successor, accompanied by its reciprocal in the opposite table. -/
def trq_close (Q : X → X → Prop) (e o d : X) (K L : X → X → X → Prop) :=
  ∀ z, am_star Q e o z z → ro_less Q e o z d →
    ∃ x y a b, trq_orbit Q e o d x ∧ trq_move Q e o d x y ∧
      trm_cell Q e o K L y a b ∧ ro_less Q e o z a ∧ ro_less Q e o a d ∧
      am_mul Q e o a b e

theorem trq_close_iff (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (ee : IntrinsicSum Q e e d) :
    trq_close Q e o d K L ↔ trq_fine Q e o d := by
  constructor
  · intro close q pq
    obtain ⟨z,qz⟩ := (an_group w).reversible.onto q d
    have sz := ro_difference w (ro_self w pq.1) (ro_self w (trq_two w ee).1) qz
    obtain ⟨x,y,a,b,hx,xy,h,za,_⟩ := close z sz ⟨q,pq,an_swap w qz⟩
    obtain ⟨g,_,xg⟩ := (trq_grow w ee hx).2.2 _ xy
    obtain ⟨r,_,ar,_,gr,_⟩ := trq_error w read ee hx xy xg h
    obtain ⟨v,aq⟩ := (an_group w).reversible.total a q
    have dv := (ro_translate w qz (an_swap w aq)).mp za
    exact ⟨g,⟨x,y,hx,xy,xg⟩,ro_trans w gr ((ro_translate w ar aq).mpr dv)⟩
  rintro fine z _ ⟨q,pq,zq⟩
  have pd := trq_two w ee
  obtain ⟨u,pu,du⟩ := trq_ratio w pd pq
  obtain ⟨g,⟨x,y,hx,xy,xg⟩,gu⟩ := fine u pu
  obtain ⟨a,b,h⟩ := trm_cell_total w read xy.2.1
  obtain ⟨r,t,ar,dg,_,rt,_⟩ := trq_error w read ee hx xy xg h
  have rq := ro_trans w rt ((ro_dilate w pd dg du).mp gu)
  obtain ⟨v,aq⟩ := (an_group w).reversible.total a q
  have dv := (ro_translate w ar aq).mp rq
  have za := (ro_translate w (an_swap w zq) (an_swap w aq)).mpr dv
  obtain ⟨ya,ab⟩ := (trm_cell_iff w read xy.2.1).mp h
  exact ⟨x,y,a,b,hx,xy,h,za,trq_under w ee (trq_push hx xy) ya,ab⟩

theorem trq_close_marks (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (ee : IntrinsicSum Q e e d) :
    trq_close Q e o d K L ↔ tr_marks Q e o :=
  (trq_close_iff w read ee).trans (trq_fine_iff w ee)

/- 15. Strict ordering of six labels -/

/-- The six rows of a step strictly above the unit are distinct. The
    middle comparison follows from twice the shifted input falling
    below the unit and twice the reciprocal rising above it. -/
theorem trs_six (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (ee : IntrinsicSum Q e e d)
    (hx : trq_orbit Q e o d x) (xy : trq_move Q e o d x y)
    (et : IntrinsicSum Q e t y) (ut : IntrinsicSum Q u t o)
    (ka : K t e a) (lb : L u e b) (ex : ro_less Q e o e x) :
    ro_less Q e o u o ∧ ro_less Q e o o t ∧ ro_less Q e o t b ∧
    ro_less Q e o b e ∧ ro_less Q e o e x ∧ ro_less Q e o x y ∧
    ro_less Q e o y a ∧ ro_less Q e o a d := by
  have py := xy.2.1
  have step := (trq_grow w ee hx).2.2 _ xy
  have ey := ro_trans w ex step
  have ot := (ro_translate w ((an_group w).reversible.zero (ra_origin w) e).2 et).mpr ey
  have pt := (ro_pos_iff w).mpr ot
  obtain ⟨cube,ab⟩ := (trm_at w read py et ut).mp ⟨ka,lb⟩
  have ya := (cq_grow w py cube).1 ey
  have ad := trq_under w ee (trq_push hx xy) cube
  have pb := trm_inv_pos w (cq_pos w py cube) ab
  have ba := ah_reverse w (cq_axis w pb) ab
  have be := (ro_dilate w pb (am_one_right w (cq_axis w pb)) ba).mp (ro_trans w ey ya)
  refine ⟨⟨t,pt,ut⟩,ot,?_,be,ex,step,ya,ad⟩
  obtain ⟨s,yy,ys⟩ := cube
  have rs := cq_axis w (ro_times w py py yy)
  have sa := (ro_dilate w (ro_times w py py yy) (am_one_right w rs)
    (ah_reverse w rs ys)).mp ey
  obtain ⟨v,yv,_⟩ := am_total w (cq_axis w py) t
  have rt := cq_axis w pt
  have tv := (ro_dilate w pt (am_one_right w rt) (ah_reverse w rt yv)).mp ey
  obtain ⟨k,yt⟩ := (an_group w).reversible.total y t
  have ks := (ro_translate w yt (ag_distrib w et (am_one_right w (cq_axis w py)) yv yy)).mp tv
  obtain ⟨r,td,_⟩ := am_total w rt d
  have tt := (rc_mul_step w ee (am_one_right w rt)).mp td
  have re := (ro_translate w (az_rotate w et tt yt) ee).mpr (ro_trans w ks (ro_trans w sa ad))
  obtain ⟨j,bd,_⟩ := am_total w (cq_axis w pb) d
  have ej := (ro_dilate w pb ba bd).mp ad
  have rd := cq_axis w (trq_two w ee)
  exact (ro_dilate w (trq_two w ee) (ah_reverse w rd td) (ah_reverse w rd bd)).mpr
    (ro_trans w re ej)

/- 16. Recording and recovery from the edge condition -/

open Concise.ContactInput

/-- All clauses refer to one marked solution. None of the limit or
    cofinality conditions is a premise of the reconstruction. -/
def trq_report (Q : X → X → Prop) (e o d : X) (K L : X → X → X → Prop) :=
  (∀ x, trq_orbit Q e o d x → ro_less Q e o x d ∧
    ∃ y, trq_move Q e o d x y ∧ trq_orbit Q e o d y ∧ ro_less Q e o x y) ∧
  (∀ x y z a b, ro_positive Q e o x → ro_positive Q e o y → IntrinsicSum Q x x z →
    trm_cell Q e o K L y a b →
      (trq_move Q e o d x y ↔ am_mul Q e o y a z) ∧
      (trq_move Q e o d x y ↔ am_mul Q e o z b y)) ∧
  (∀ x y u v a i, trq_move Q e o d x u → trq_move Q e o d y v →
    trm_ratio Q e o K L x y a → trm_ratio Q e o K L u v i →
    trq_move Q e o e a i ∧ (SameRow Q a i ↔ SameRow Q x y)) ∧
  (trq_fine Q e o d ↔ tr_marks Q e o) ∧
  (trq_close Q e o d K L ↔ tr_marks Q e o) ∧
  (trq_thin Q e o d ↔ tr_free Q e o) ∧
  (∀ s, cq_lub Q e o (trq_orbit Q e o d) s ↔
    tr_free Q e o ∧ ro_positive Q e o s ∧ cq_cube Q e o s d) ∧
  (∀ s, trq_approach Q e o d s ↔ tr_marks Q e o ∧ ro_positive Q e o s ∧ cq_cube Q e o s d) ∧
  ((∃ s, cq_lub Q e o (trq_orbit Q e o d) s) ↔ tr_free Q e o ∧ ∃ x, K x e d) ∧
  ((∃ s, trq_approach Q e o d s) ↔ tr_marks Q e o ∧ ∃ x, L x e d) ∧
  ((∃ x, K x e d) ↔ ∃ x, L x e d)

theorem trq_build (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (ee : IntrinsicSum Q e e d) :
    trq_report Q e o d K L := by
  have pd := trq_two w ee
  refine ⟨?_,fun _ _ _ _ _ => trq_balance w read ee,
    fun _ _ _ _ _ _ xu yv xy uv =>
      ⟨trm_ratio_move w read pd xu yv xy uv,trq_ratio_fixed w read pd xu yv xy uv⟩,
    trq_fine_iff w ee,trq_close_marks w read ee,trq_thin_iff w ee,
    fun _ => trq_sup_iff w ee,fun _ => trq_approach_iff w ee,trq_columns w read ee⟩
  intro x hx
  obtain ⟨px,_,grow⟩ := trq_grow w ee hx
  obtain ⟨y,xy⟩ := trm_next w pd px
  exact ⟨trq_inside w ee hx,y,xy,trq_push hx xy,grow _ xy⟩

theorem trq_return (h : edgeReturn Q) :
    let R := tl_missing (translateAll Q)
    ∃ e o d K L, rax_solution Q e K L ∧ Concise.ContactInput.readings Q e K L ∧
      Concise.ContactInput.readings R e K L ∧ IntrinsicSum Q e e d ∧
      ∀ T, pure_chain K L
        (edgeReturn Q ∧ (edgeReturn Q ↔ rows Q) ∧ Equivalent Q R ∧ edgeReturn R ∧
          trq_report Q e o d K L ∧ trq_report R e o d K L ∧
          cq_findings Q e o K L ∧ (∀ Z W, pure_chain K L Z W → (W ↔ Z))) T → T := by
  obtain ⟨e,o,f,M,D,P,w,_⟩ := ixc_select (ce_previous.mp h)
  obtain ⟨d,ee⟩ := (an_group w).reversible.total e e
  obtain ⟨a,again,_⟩ := tl_repeat (ce_rows.mp h)
  have r := tl_pair w
  have b := tl_again w a r
  have s := au_build w
  exact ⟨e,o,d,_,_,rax_solution_iff.mpr s,r,b,ee,
    au_register _ ⟨h,ce_rows,a,ce_rows.mpr again,trq_build w r ee,
      trq_build (au_marked a w) b ((a.sum _ _ _).mp ee),cq_readings w r,
      fun _ _ => au_chain_iff s⟩ X Q e _ _ s⟩

/- 17. Comparison with the earlier thermal decay criterion -/

/-- Counting names and the former geometric marks use the same successor
    and zero relation when the contact frame has an actual axis. -/
theorem trm_mark (w : rw_marked Q e o f M D P) (p : Spine Q e g o) :
    rc_count Q e o x ↔ Projective.Mark Q e x := by
  constructor
  · intro hx
    apply rc_induct hx (Projective.Mark Q e)
    · exact fun _ r => Projective.Mark.zero ((am_is_zero w).mpr r)
    intro a b ha ma s
    exact ma.step ⟨ma.radial,.inl rfl,(p.aligned_axis b).mp (rc_axis w (rc_succ ha s)),s⟩
  exact fun h => h (rc_count Q e o) (fun _ z => rc_null ((am_is_zero w).mp z))
    (fun _ _ a s => rc_succ a s.2.2.2)

theorem trm_adjoint (w : rw_marked Q e o f M D P) (p : Spine Q e g o) (anc : Anchor Q e)
    (h : am_star Q e o a b) : Adjoint Q e g a b := by
  rcases h with ⟨r,t⟩|⟨H,J,m,ea,be⟩
  · obtain rfl := p.pin ((am_is_zero w).mpr r)
    obtain rfl := p.pin ((am_is_zero w).mpr t)
    exact adjoint_zero p
  exact rs_adjoint p anc (am_exact w m) ea be

theorem trm_star (w : rw_marked Q e o f M D P) (p : Spine Q e g o) (anc : Anchor Q e)
    (ra : Radial Q e a) (h : Adjoint Q e g a b) : am_star Q e o a b := by
  obtain ⟨x,_,s,_⟩ := am_star_total w (rw_align ra)
  exact adjoint_unique p (trm_adjoint w p anc s) h ▸ s

/-- The cone of represented norms is precisely the cone of squares
    of fixed scalar rows. -/
theorem trm_cone (w : rw_marked Q e o f M D P) (p : Spine Q e g o) (anc : Anchor Q e) :
    SquareValue Q e g a ↔ ro_real_square Q e o a := by
  constructor
  · rintro ⟨x,y,ad,xy⟩
    exact rr_norm w (trm_star w p anc (product_axes xy).1 ad)
      ((tx_product w p ad.1).mpr xy)
  rintro ⟨x,s,xx⟩
  have ad := trm_adjoint w p anc s
  exact ⟨x,x,ad,(tx_product w p ad.1).mp xx⟩

theorem trm_order_mark (w : rw_marked Q e o f M D P) (p : Spine Q e g o) (anc : Anchor Q e)
    (rx : Radial Q e x) (ry : Radial Q e y) :
    NormBelow Q e g x y ↔ SameRow Q x y ∨ ro_less Q e o x y := by
  constructor
  · rintro ⟨z,h,xz⟩
    rcases ro_cases w z with zero|live
    · have eq := (norm_equal p xz).mpr ((am_is_zero w).mpr zero)
      exact .inl (eq ▸ am_refl)
    exact .inr ⟨z,⟨(trm_cone w p anc).mp h,live⟩,
      ((p.incidence.projective_plus p.moves _ _ _).mpr xz).2.2.2⟩
  rintro (r|⟨z,h,xz⟩)
  · have xo := ((an_group w).reversible.zero (ra_origin w) x).2
    exact ⟨o,(trm_cone w p anc).mpr ro_zero,
      (p.incidence.projective_plus p.moves _ _ _).mp
        ⟨rx,zero_axis p.origin,ry,(ag_rows w am_refl am_refl r).mp xo⟩⟩
  exact ⟨z,(trm_cone w p anc).mpr h.1,
    (p.incidence.projective_plus p.moves _ _ _).mp
      ⟨rx,(p.aligned_axis z).mp (cq_axis w h),ry,xz⟩⟩

/-- A non-strict bound on all fixed values gives a strict bound for each
    positive value by taking the next mark. The converse uses the zero mark
    for all nonpositive fixed values. -/
theorem trm_bound (w : rw_marked Q e o f M D P) (p : Spine Q e g o) (anc : Anchor Q e) :
    hr_bounded Q e g ↔ tr_marks Q e o := by
  constructor
  · intro bound x px
    have ad := trm_adjoint w p anc (ro_self w px.1)
    obtain ⟨i,mi,xi⟩ := bound x ad
    obtain ⟨j,hj,ij,_⟩ := rc_successor w ((trm_mark w p).mpr mi)
    have lt := roc_next w ij
    refine ⟨j,hj,?_⟩
    rcases (trm_order_mark w p anc ad.1 mi.radial).mp xi with r|l
    · exact ro_lt_rows w lt (am_rev r) am_refl
    exact ro_trans w l lt
  intro bound x ax
  have sx := trm_star w p anc ax.1 ax
  rcases ro_total w sx am_star_zero with r|lt|gt
  · exact ⟨o,Projective.Mark.zero p.origin,
      (trm_order_mark w p anc ax.1 (zero_axis p.origin)).mpr (.inl r)⟩
  · exact ⟨o,Projective.Mark.zero p.origin,
      (trm_order_mark w p anc ax.1 (zero_axis p.origin)).mpr (.inr lt)⟩
  obtain ⟨i,hi,xi⟩ := bound x ((ro_pos_iff w).mpr gt)
  have mi := (trm_mark w p).mp hi
  exact ⟨i,mi,(trm_order_mark w p anc ax.1 mi.radial).mpr (.inr xi)⟩

/-- A returning frame suffices to compare the range criterion with
    the mark bound. The test for nonpositive fixed values uses zero. -/
theorem trm_range (w : rw_marked (Links K) e o f M D P)
    (r : ReturnsAt K e g o) : Range.Unique K ↔ tr_marks (Links K) e o := by
  have p := r.spine
  have anc := (geometry r).2.1
  apply Iff.trans (Range.unique_bound r)
  apply Iff.trans _ (trm_bound w p anc)
  constructor
  · intro bound x ax
    have sx := trm_star w p anc ax.1 ax
    rcases ro_total w sx am_star_zero with z|lt|gt
    · exact ⟨o,Projective.Mark.zero p.origin,
        (trm_order_mark w p anc ax.1 (zero_axis p.origin)).mpr (.inl z)⟩
    · exact ⟨o,Projective.Mark.zero p.origin,
        (trm_order_mark w p anc ax.1 (zero_axis p.origin)).mpr (.inr lt)⟩
    exact bound x ((trm_cone w p anc).mpr ((ro_pos_iff w).mpr gt).1)
  exact fun bound x sx => bound x (trm_adjoint w p anc (ro_self w ((trm_cone w p anc).mp sx)))

theorem trm_decay (w : rw_marked (Links K) e o f M D P)
    (r : ReturnsAt K e g o) {a b : Nat} (pos : 1 ≤ b) :
    rg_decays K e g a b ↔ tr_marks (Links K) e o ∧ b < a :=
  (rg_sharp r pos).trans (and_congr (trm_range w r) Iff.rfl)

theorem trm_decay_iff (w : rw_marked (Links K) e o f M D P)
    (r : ReturnsAt K e g o) :
    rg_decays K e g 3 2 ↔ tr_marks (Links K) e o :=
  (trm_decay w r (a:=3) (b:=2) (Nat.le.step (Nat.le.refl))).trans
    ⟨And.left,fun marks => ⟨marks,Nat.le.refl⟩⟩

/- 18. Decay and observations on the same table -/

/-- The same comparison of stages works at the original thermal
    exponents and gives the strict exponent criterion at all scales. -/
theorem trq_heat (w : rw_marked (Links K) e o f M D P)
    (read : Concise.ContactInput.readings (Links K) e K L)
    (r : ReturnsAt K e g o) (ee : IntrinsicSum (Links K) e e d) :
    (rg_decays K e g 3 2 ↔ trq_fine (Links K) e o d) ∧
    (rg_decays K e g 3 2 ↔ trq_close (Links K) e o d K L) ∧
    (∀ a b : Nat, 1 ≤ b → (rg_decays K e g a b ↔ trq_close (Links K) e o d K L ∧ b < a)) ∧
    ((∃ s, trq_approach (Links K) e o d s) ↔ rg_decays K e g 3 2 ∧ ∃ x, K x e d) := by
  have m := trm_decay_iff w r
  have c := trq_close_marks w read ee
  have p := trq_columns w read ee
  exact ⟨m.trans (trq_fine_iff w ee).symm,m.trans c.symm,
    fun _ _ h => (trm_decay w r h).trans (and_congr c.symm Iff.rfl),
    p.2.1.trans (and_congr m.symm p.2.2.symm)⟩

theorem trq_output_iff (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) (h : tr_marks Q e o) :
    (tx_root Q e o ↔ ∃ x, K x e d) ∧
    (tx_root Q e o ↔ ∃ x, L x e d) ∧
    (tx_root Q e o ↔ ∃ s, cq_lub Q e o (trq_orbit Q e o d) s) ∧
    (tx_root Q e o ↔ ∃ s, trq_approach Q e o d s) := by
  have q := (cq_column w read (trq_two w ee)).2.2
  have k := (cq_double w ee).trans q.1.symm
  have l := (cq_double w ee).trans q.2.symm
  have p := trq_columns w read ee
  exact ⟨k,l,k.trans (Iff.trans ⟨fun u => ⟨trq_no_cap w h,u⟩,And.right⟩ p.1.symm),
    l.trans (Iff.trans ⟨fun u => ⟨h,u⟩,And.right⟩ p.2.1.symm)⟩

/- 19. Identifying the two earlier signed tables -/

/-- Moving the second argument in a row comparison agrees with moving
    the first argument in the earlier reversed entry test. -/
theorem tmh_value (w : rw_marked (Links K) e o f M D P)
    (s : rf_solution (Links K) e K L) :
    Projective.pairing (Links K) e x y z ↔ ap_value (Links K) e o x y z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,proc,eq,_⟩ := oc_again s
  have base := cf_move_base eq proc.1
  exact (ent_pairing base).symm.trans (ab_value w s.1).symm

theorem tmh_times (w : rw_marked Q e o f M D P) (p : Spine Q e g o)
    (h : Projective.times Q e x y z) : am_mul Q e o x y z := by
  have m := (p.incidence.projective_times p.moves _ _ _).mp h
  exact (tx_product w p (product_axes m).2).mpr m

theorem tmh_cube (w : rw_marked Q e o f M D P) (p : Spine Q e g o)
    (h : Cube Q e x y) : cq_cube Q e o x y := by
  obtain ⟨s,xx,sx⟩ := h
  have m := tmh_times w p xx
  exact ⟨s,m,ah_reverse w (ad_axis w m) (tmh_times w p sx)⟩

theorem tmh_compact (w : rw_marked (Links K) e o f M D P)
    (p : Spine (Links K) e g o) (s : rf_solution (Links K) e K L)
    (h : Dual (Links K) e true x y z) : ac_compact (Links K) e o x y z := by
  obtain ⟨a,⟨t,read,add⟩,cube⟩ := h
  obtain ⟨u,aa,au⟩ := tmh_cube w p cube
  exact ⟨t,(tmh_value w s).mp read,a,u,add.2.2.2,aa,au⟩

theorem tmh_other (w : rw_marked (Links K) e o f M D P)
    (p : Spine (Links K) e g o) (s : rf_solution (Links K) e K L)
    (h : Dual (Links K) e false x y z) : ac_partner (Links K) e o x y z := by
  obtain ⟨a,⟨t,read,sub⟩,out⟩ := h
  change ∃ d, Cube (Links K) e a d ∧ ((Origin (Links K) d ∧ Origin (Links K) z) ∨
    Projective.inverse (Links K) e d z) at out
  obtain ⟨d,cube,inv⟩ := out
  obtain ⟨n,tn,_⟩ := (an_group w).inverse t
  obtain ⟨u,aa,au⟩ := tmh_cube w p cube
  have ta : IntrinsicSum (Links K) t a e := sub.2.2.2
  refine ⟨t,n,d,(tmh_value w s).mp read,tn,⟨a,u,ro_back w (an_swap w ta) tn,aa,au⟩,?_⟩
  exact inv.imp (fun z => ⟨(am_is_zero w).mp z.1,(am_is_zero w).mp z.2⟩)
    (fun hz => tmh_times w p hz)

/-- The same two tables used by the history satisfy the row reading rule
    on the actual contact names, including the reciprocal at its pole. -/
theorem tmh_readings (w : rw_marked (Links K) e o f M D P)
    (r : ReturnsAt K e g o) (s : rf_solution (Links K) e K L) :
    Concise.ContactInput.readings (Links K) e K L := by
  have sep : DistinctAxis (Links K) e := s.1
  obtain ⟨p,anc,ab,k⟩ := geometry r
  have l := (sgl_equation.mp s).2.2
  apply (tl_formula w).mpr
  constructor
  · intro x y z
    apply Iff.trans (k x y z)
    refine ⟨tmh_compact w p s,?_⟩
    intro val
    obtain ⟨u,ru,t,_⟩ := Polar.dual_value p anc ab true x y
    have zu := sep ru (ac_compact_unique w val (tmh_compact w p s t))
    exact zu.symm ▸ t
  intro x y z
  apply Iff.trans (l x y z)
  refine ⟨tmh_other w p s,?_⟩
  intro val
  obtain ⟨u,ru,t,_⟩ := Polar.dual_value p anc ab false x y
  have zu := sep ru (ac_partner_unique w val (tmh_other w p s t))
  exact zu.symm ▸ t

/- 20. Two actual histories -/

/-- Two exhaustive histories. Their actual signed tables also satisfy
    the row reading rule, and both admit the strict counting bound.
    Only the second history realizes a cube root of the doubled unit. -/
theorem tmh_pair :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (U V : Y → Y → Y → Prop)
      (e o f g : X) (i j k l : Y) (M D P : X → X → Prop) (A B C : Y → Y → Prop),
      rw_marked (Links K) e o f M D P ∧ rw_marked (Links U) i j k A B C ∧
      ReturnsAt K e g o ∧ ReturnsAt U i l j ∧
      Concise.ContactInput.readings (Links K) e K L ∧
      Concise.ContactInput.readings (Links U) i U V ∧
      tr_marks (Links K) e o ∧ tr_marks (Links U) i j ∧
      ¬ tx_root (Links K) e o ∧ tx_root (Links U) i j ∧
      (∃ S, cu_history K L e g o S) ∧ ∃ T, cu_history U V i l j T := by
  obtain ⟨X,K,L,e,g,o,S,h,miss,low,_⟩ := mc_first
  obtain ⟨Y,U,V,i,l,j,T,p,hit,high,_⟩ := mc_second
  obtain ⟨f,M,D,P,v,b⟩ := tx_present h.1 h.2.2.2.1
  obtain ⟨k,A,B,C,w,c⟩ := tx_present p.1 p.2.2.2.1
  exact ⟨X,Y,K,L,U,V,e,o,f,g,i,j,k,l,M,D,P,A,B,C,v,w,h.1,p.1,
    tmh_readings v h.1 h.2.2.2.1,tmh_readings w p.1 p.2.2.2.1,
    (trm_bound v h.1.spine (geometry h.1).2.1).mp low,
    (trm_bound w p.1.spine (geometry p.1).2.1).mp high,
    (fun t => miss (b.mpr t)),c.mp hit,⟨S,h⟩,⟨T,p⟩⟩

/- 21. Finite avoidance -/

/-- Equality of arbitrary rows can be tested by the zero row of a difference. -/
theorem trs_decide (w : rw_marked Q e o f M D P) (x y : X) :
    SameRow Q x y ∨ ¬ SameRow Q x y := by
  obtain ⟨b,xb⟩ := (an_group w).reversible.onto x y
  have xo := ((an_group w).reversible.zero (ra_origin w) x).2
  rcases ro_cases w b with bo|nb
  · exact .inl ((an_group w).single xo ((ag_rows w am_refl bo am_refl).mp xb))
  exact .inr (fun r => nb ((an_group w).cancel xb xo (am_rev r)))


/-- The six labels of an orbit transition and its opposite unit-column readings. -/
def trs_cells (Q : X → X → Prop) (e o d : X) (K L : X → X → X → Prop) (x y t u a b : X) :=
  trq_move Q e o d x y ∧ IntrinsicSum Q e t y ∧ IntrinsicSum Q u t o ∧ K t e a ∧ L u e b

/-- All six positions separate samples with strictly ordered starting rows.
    No injectivity of cubing on the full scalar field is required. -/
theorem trs_distinct (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) {x' y' t' u' a' b' : X}
    (h : trs_cells Q e o d K L x y t u a b) (h' : trs_cells Q e o d K L x' y' t' u' a' b')
    (lt : ro_less Q e o x x') :
    ¬ SameRow Q x x' ∧ ¬ SameRow Q y y' ∧ ¬ SameRow Q t t' ∧
      ¬ SameRow Q u u' ∧ ¬ SameRow Q a a' ∧ ¬ SameRow Q b b' := by
  obtain ⟨xy,et,ut,v⟩ := h
  obtain ⟨xy',et',ut',v'⟩ := h'
  have yy := (trm_order w (trq_two w ee) xy xy').mp lt
  have tt := ro_strict w ((ro_translate w et et').mpr yy)
  have uu : ¬ SameRow Q u u' := fun r => tt ((an_group w).cancel
    ((ag_rows w r am_refl am_refl).mp ut) ut' am_refl)
  obtain ⟨ya,ab⟩ := (trm_at w read xy.2.1 et ut).mp v
  obtain ⟨ya',ab'⟩ := (trm_at w read xy'.2.1 et' ut').mp v'
  have aa := ro_strict w (cq_strict w xy.2.1 xy'.2.1 ya ya' yy)
  have pb := trm_inv_pos w (cq_pos w xy.2.1 ya) ab
  have rb := cq_axis w pb
  refine ⟨ro_strict w lt,ro_strict w yy,tt,uu,aa,?_⟩
  intro bb
  have other := am_move w ab' am_refl (am_rev bb) am_refl
  exact aa ((am_cancel w pb.2 (ah_reverse w rb ab) (ah_reverse w rb other)).mpr am_refl)

/-- A family of transitions exists arbitrarily far along the orbit. -/
def trs_supply (Q : X → X → Prop) (e o d : X) (K L : X → X → X → Prop)
    (T : X → X → X → X → X → X → Prop) :=
  ∀ r, trq_orbit Q e o d r → ∃ x y t u a b, trq_orbit Q e o d x ∧ ro_less Q e o r x ∧
    trs_cells Q e o d K L x y t u a b ∧ T x y t u a b

theorem trs_initial (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) : trs_supply Q e o d K L (fun _ _ _ _ _ _ => True) := by
  intro r hr
  obtain ⟨x,rx⟩ := trm_next w (trq_two w ee) (trq_grow w ee hr).1
  obtain ⟨y,xy⟩ := trm_next w (trq_two w ee) rx.2.1
  obtain ⟨a,b,t,u,et,ut,out⟩ := trm_cell_total w read xy.2.1
  exact ⟨x,y,t,u,a,b,trq_push hr rx,(trq_grow w ee hr).2.2 _ rx,⟨xy,et,ut,out⟩,True.intro⟩

/-- Keep the previous tests and avoid a finite batch in one further position.
    If the first candidate collides, a strictly later candidate cannot collide. -/
theorem trs_avoid (w : rw_marked Q e o f M D P) (batch : Batch S)
    {T : X → X → X → X → X → X → Prop} (h : trs_supply Q e o d K L T)
    (pick : X → X → X → X → X → X → X)
    (diff : ∀ {x y t u a b x' y' t' u' a' b'}, trs_cells Q e o d K L x y t u a b →
      trs_cells Q e o d K L x' y' t' u' a' b' → ro_less Q e o x x' →
        ¬ SameRow Q (pick x y t u a b) (pick x' y' t' u' a' b')) :
    trs_supply Q e o d K L (fun x y t u a b =>
      (∀ z, S z → ¬ SameRow Q (pick x y t u a b) z) ∧ T x y t u a b) := by
  let keep := fun V : X → Prop => trs_supply Q e o d K L (fun x y t u a b =>
    (∀ z, V z → ¬ SameRow Q (pick x y t u a b) z) ∧ T x y t u a b)
  obtain ⟨V,fin,eq⟩ := batch
  have ok : keep V := by
    apply fin keep
    · intro r hr
      obtain ⟨x,y,t,u,a,b,hx,lt,c,v⟩ := h r hr
      exact ⟨x,y,t,u,a,b,hx,lt,c,(fun _ f => f.elim),v⟩
    intro U z ih r hr
    obtain ⟨x,y,t,u,a,b,hx,lt,c,free,v⟩ := ih r hr
    rcases trs_decide w (pick x y t u a b) z with row|ne
    · obtain ⟨i,j,k,l,m,n,hi,gt,c',late,v'⟩ := ih x hx
      refine ⟨i,j,k,l,m,n,hi,ro_trans w lt gt,c',?_,v'⟩
      rintro q (old|rfl)
      · exact late _ old
      exact fun s => diff c c' gt (am_trans row (am_rev s))
    refine ⟨x,y,t,u,a,b,hx,lt,c,?_,v⟩
    rintro q (old|rfl)
    · exact free _ old
    exact ne
  intro r hr
  obtain ⟨x,y,t,u,a,b,hx,lt,c,free,v⟩ := ok r hr
  exact ⟨x,y,t,u,a,b,hx,lt,c,(fun z old => free z ((eq z).mp old)),v⟩

/- 22. Fresh stages with persistent comparisons -/

/-- All six labels can simultaneously avoid every row in an old batch,
    even if the starting sample must exceed a specified orbit value. -/
theorem trs_fresh (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) (batch : Batch S) (seed : trq_orbit Q e o d p) :
    ∃ x y t u a b, trq_orbit Q e o d x ∧ trs_cells Q e o d K L x y t u a b ∧
      ro_less Q e o p x ∧ ∀ z, S z → ¬ SameRow Q x z ∧ ¬ SameRow Q y z ∧ ¬ SameRow Q t z ∧
        ¬ SameRow Q u z ∧ ¬ SameRow Q a z ∧ ¬ SameRow Q b z := by
  have hb := trs_avoid w batch (trs_initial w read ee) (fun _ _ _ _ _ b => b)
    (fun h j l => (trs_distinct w read ee h j l).2.2.2.2.2)
  have ha := trs_avoid w batch hb (fun _ _ _ _ a _ => a)
    (fun h j l => (trs_distinct w read ee h j l).2.2.2.2.1)
  have hu := trs_avoid w batch ha (fun _ _ _ u _ _ => u)
    (fun h j l => (trs_distinct w read ee h j l).2.2.2.1)
  have ht := trs_avoid w batch hu (fun _ _ t _ _ _ => t)
    (fun h j l => (trs_distinct w read ee h j l).2.2.1)
  have hy := trs_avoid w batch ht (fun _ y _ _ _ _ => y)
    (fun h j l => (trs_distinct w read ee h j l).2.1)
  have hx := trs_avoid w batch hy (fun x _ _ _ _ _ => x)
    (fun h j l => (trs_distinct w read ee h j l).1)
  obtain ⟨x,y,t,u,a,b,orbit,lt,c,fx,fy,ft,fu,fa,fb,_⟩ := hx p seed
  exact ⟨x,y,t,u,a,b,orbit,c,lt,fun z old =>
    ⟨fx z old,fy z old,ft z old,fu z old,fa z old,fb z old⟩⟩

/-- One common time bound for both comparison cells and the entire old state. -/
theorem trs_collect {S : Nat → X → Prop} (hist : cu_history K L e g o S)
    (n : Nat) (d x y t u a b : X) :
    ∃ m, n < m ∧ ∀ j, m ≤ j → (∀ z, S n z → S j z) ∧
      S j e ∧ S j o ∧ S j d ∧ S j x ∧ S j y ∧ S j t ∧ S j u ∧ S j a ∧ S j b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,cover,steps⟩ := hist
  have old := (steps n).1
  have more := Release.insert b (Release.insert a (Release.insert u (Release.insert t
    (Release.insert y (Release.insert x (Release.insert d (Release.insert o (Release.insert e old))))))))
  obtain ⟨m,keep⟩ := cover _ more
  refine ⟨m+(n+1),Nat.le_add_left (n+1) m,?_⟩
  intro j late
  have all := keep j (Nat.le_trans (Nat.le_add_right m (n+1)) late)
  exact ⟨fun z sz => all z (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl sz))))))))),
    all e (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr rfl))))))))),
    all o (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr rfl)))))))),
    all d (.inl (.inl (.inl (.inl (.inl (.inl (.inr rfl))))))),
    all x (.inl (.inl (.inl (.inl (.inl (.inr rfl)))))),
    all y (.inl (.inl (.inl (.inl (.inr rfl))))),
    all t (.inl (.inl (.inl (.inr rfl)))),
    all u (.inl (.inl (.inr rfl))),all a (.inl (.inr rfl)),all b (.inr rfl)⟩


/-- At every finite stage one later transition has six previously absent
    rows. Both cells and the whole old state are eventually present together. -/
theorem trs_schedule {S : Nat → X → Prop} (w : rw_marked (Links K) e o f M D P)
    (read : Concise.ContactInput.readings (Links K) e K L) (hist : cu_history K L e g o S)
    (ee : IntrinsicSum (Links K) e e d) (seed : trq_orbit (Links K) e o d p) (n : Nat) :
    ∃ x y t u a b, trq_orbit (Links K) e o d x ∧ trq_move (Links K) e o d x y ∧
      IntrinsicSum (Links K) e t y ∧ IntrinsicSum (Links K) u t o ∧ K t e a ∧ L u e b ∧
      ro_less (Links K) e o p x ∧
      (∀ z, S n z → ¬ SameRow (Links K) x z ∧ ¬ SameRow (Links K) y z ∧
        ¬ SameRow (Links K) t z ∧ ¬ SameRow (Links K) u z ∧
        ¬ SameRow (Links K) a z ∧ ¬ SameRow (Links K) b z) ∧
      ∃ m, n < m ∧ ∀ j, m ≤ j → (∀ z, S n z → S j z) ∧
        S j e ∧ S j o ∧ S j d ∧ S j x ∧ S j y ∧ S j t ∧ S j u ∧ S j a ∧ S j b := by
  have batch : Batch (S n) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,steps⟩ := hist
    exact (steps n).1
  obtain ⟨x,y,t,u,a,b,hx,⟨xy,et,ut,ka,lb⟩,lt,fresh⟩ := trs_fresh w read ee batch seed
  exact ⟨x,y,t,u,a,b,hx,xy,et,ut,ka,lb,lt,fresh,trs_collect hist n d x y t u a b⟩

/- 23. Simultaneous growth and decay -/

/-- Each stage can be enlarged past any lower reading. The six labels
    are strictly ordered and each is new relative to the original stage.
    A single later stage suffices for them all, and all later stages retain
    the data. No external sequence of choices is requested. -/
def trq_persist (Q : X → X → Prop) (e o d : X) (K L : X → X → X → Prop)
    (S : Nat → X → Prop) :=
  ∀ n z, am_star Q e o z z → ro_less Q e o z d →
    ∃ x y t u a b, trq_orbit Q e o d x ∧ trq_move Q e o d x y ∧
      IntrinsicSum Q e t y ∧ IntrinsicSum Q u t o ∧ K t e a ∧ L u e b ∧
      am_mul Q e o a b e ∧ ro_less Q e o z a ∧
      (ro_less Q e o u o ∧ ro_less Q e o o t ∧ ro_less Q e o t b ∧
       ro_less Q e o b e ∧ ro_less Q e o e x ∧ ro_less Q e o x y ∧
       ro_less Q e o y a ∧ ro_less Q e o a d) ∧
      (∀ k, S n k → ¬ SameRow Q x k ∧ ¬ SameRow Q y k ∧
        ¬ SameRow Q t k ∧ ¬ SameRow Q u k ∧ ¬ SameRow Q a k ∧ ¬ SameRow Q b k) ∧
      ∃ m, n < m ∧ ∀ j, m ≤ j → (∀ k, S n k → S j k) ∧
        S j e ∧ S j o ∧ S j d ∧ S j x ∧ S j y ∧ S j t ∧ S j u ∧ S j a ∧ S j b

theorem trq_persist_iff {S : Nat → X → Prop} (w : rw_marked (Links K) e o f M D P)
    (read : Concise.ContactInput.readings (Links K) e K L) (hist : cu_history K L e g o S)
    (ee : IntrinsicSum (Links K) e e d) :
    trq_persist (Links K) e o d K L S ↔ trq_close (Links K) e o d K L := by
  constructor
  · intro h z sz zd
    obtain ⟨x,y,t,u,a,b,hx,xy,et,ut,ka,lb,ab,za,ord,_⟩ := h 0 z sz zd
    exact ⟨x,y,a,b,hx,xy,⟨t,u,et,ut,ka,lb⟩,za,ord.2.2.2.2.2.2.2,ab⟩
  intro close n z sz zd
  obtain ⟨i,p,c,_,hi,ip,cell,zc,_⟩ := close z sz zd
  have hp := trq_push hi ip
  obtain ⟨x,y,t,u,a,b,hx,xy,et,ut,ka,lb,px,fresh,later⟩ := trs_schedule w read hist ee hp n
  have ex := trq_le_lt w (ro_unit w) ip.2.1 (trq_band w ee hp).2.1 px
  have ord := trs_six w read ee hx xy et ut ka lb ex
  have py := ro_trans w px ((trq_grow w ee hx).2.2 _ xy)
  have pc := ((trm_cell_iff w read ip.2.1).mp cell).1
  obtain ⟨ya,ab⟩ := (trm_at w read xy.2.1 et ut).mp ⟨ka,lb⟩
  have za := ro_trans w zc (cq_strict w ip.2.1 xy.2.1 pc ya py)
  exact ⟨x,y,t,u,a,b,hx,xy,et,ut,ka,lb,ab,za,ord,fresh,later⟩

theorem trq_history_iff {S : Nat → X → Prop} (w : rw_marked (Links K) e o f M D P)
    (read : Concise.ContactInput.readings (Links K) e K L) (hist : cu_history K L e g o S)
    (ee : IntrinsicSum (Links K) e e d) :
    rg_decays K e g 3 2 ↔ trq_persist (Links K) e o d K L S :=
  (trq_heat w read hist.1 ee).2.1.trans (trq_persist_iff w read hist ee).symm

/- 24. Two closed solutions with different limits -/

open Concise.ContactInput

/-- The signed tables used in this history are exactly those used to
    measure the orbit. Include a proved statement Z in the same record. -/
def trq_history (K L : X → X → X → Prop) (e o d : X) (Z : Prop) :=
  let Q := Links K
  edgeReturn Q ∧ rax_solution Q e K L ∧ Concise.ContactInput.readings Q e K L ∧
  IntrinsicSum Q e e d ∧ Z ∧
    ∃ g S, cu_history K L e g o S ∧ rg_decays K e g 3 2 ∧
      trq_persist Q e o d K L S ∧ trq_close Q e o d K L ∧
      pure_record K (pure_record L
        (edgeReturn Q ∧ trq_report Q e o d K L ∧
          (rg_decays K e g 3 2 ↔ trq_persist Q e o d K L S) ∧
          trq_persist Q e o d K L S ∧ Z))

theorem trq_record {S : Nat → X → Prop} {Z : Prop}
    (w : rw_marked (Links K) e o f M D P) (read : Concise.ContactInput.readings (Links K) e K L)
    (ee : IntrinsicSum (Links K) e e d) (hist : cu_history K L e g o S)
    (marks : tr_marks (Links K) e o) (proof : Z) : trq_history K L e o d Z := by
  have edge := ce_rows.mpr (rw_literal.mpr ⟨_,_,_,_,_,_,w⟩)
  have sol := au_criterion.mpr (show au_fixed (Links K) e K L from
    ⟨o,f,M,D,P,w,(tl_formula w).mp read⟩)
  have heat := (trm_decay_iff w hist.1).mpr marks
  have c := (trq_close_marks w read ee).mpr marks
  have eq := trq_history_iff w read hist ee
  have p := eq.mp heat
  exact ⟨edge,rax_solution_iff.mpr sol,read,ee,proof,g,S,hist,heat,p,c,
    (au_both sol).mpr ⟨edge,trq_build w read ee,eq,p,proof⟩⟩

/-- Both examples reproduce the old entries, add arbitrarily close
    observations on six new rows and satisfy the same decay criterion.
    Only one realizes the limiting input. -/
theorem trq_examples :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (U V : Y → Y → Y → Prop)
      (e o d : X) (i j c : Y),
      trq_history K L e o d
        ((¬ ∃ x, K x e d) ∧ (¬ ∃ x, L x e d) ∧
         (¬ ∃ s, cq_lub (Links K) e o (trq_orbit (Links K) e o d) s) ∧
         ¬ cq_decided (Links K) e o) ∧
      trq_history U V i j c
        ((∃ x, U x i c) ∧ (∃ x, V x i c) ∧
         ∃ s, trq_approach (Links U) i j c s ∧
           cq_lub (Links U) i j (trq_orbit (Links U) i j c) s ∧
           cq_cube (Links U) i j s c ∧
           ∀ x, trq_orbit (Links U) i j c x → ro_less (Links U) i j x s) := by
  obtain ⟨X,Y,K,L,U,V,e,o,_,_,i,j,_,_,_,_,_,_,_,_,w,v,_,_,r,t,m,n,miss,hit,⟨_,h⟩,⟨_,k⟩⟩ := tmh_pair
  obtain ⟨d,ee⟩ := (an_group w).reversible.total e e
  obtain ⟨c,ii⟩ := (an_group v).reversible.total i i
  obtain ⟨ka,la,sup,_⟩ := trq_output_iff w r ee m
  obtain ⟨ub,vb,_,ap⟩ := trq_output_iff v t ii n
  obtain ⟨s,hs⟩ := ap.mp hit
  have ls := trq_approx_lub hs
  exact ⟨X,Y,K,L,U,V,e,o,d,i,j,c,
    trq_record w r ee h m ⟨fun z => miss (ka.mpr z),fun z => miss (la.mpr z),
      fun z => miss (sup.mpr z),(cq_exclude w miss).1⟩,
    trq_record v t ii k n ⟨ub.mp hit,vb.mp hit,s,hs,ls,(trq_limit v ii ls).2,
      fun _ => trq_unreached v ii ls⟩⟩

#print axioms trq_two
#print axioms trq_rise
#print axioms trq_irrefl
#print axioms trq_total
#print axioms trq_split
#print axioms trq_above
#print axioms trq_lt_le
#print axioms trq_le_lt
#print axioms trq_ratio
#print axioms trq_gap
#print axioms trq_fine
#print axioms trq_approach
#print axioms trq_first
#print axioms trq_push
#print axioms trq_induct
#print axioms trq_cube_eq
#print axioms trq_balance
#print axioms trq_ratio_fixed
#print axioms trq_new_values
#print axioms trq_fine_iff
#print axioms trq_thin_iff
#print axioms trq_no_cap
#print axioms trq_compare_steps
#print axioms trq_barrier
#print axioms trq_overtake
#print axioms trq_profile
#print axioms trq_thin
#print axioms trq_walk
#print axioms trq_drive
#print axioms trq_marks_fine
#print axioms trq_free_thin
#print axioms trq_approx_lub
#print axioms trq_drop
#print axioms trq_lub_thin
#print axioms trq_approx_fine
#print axioms tre_le_trans
#print axioms tre_sum_le
#print axioms tre_mul_le
#print axioms tre_square
#print axioms tre_four
#print axioms tre_factor
#print axioms tre_range
#print axioms tre_ratio
#print axioms tre_half
#print axioms tre_bound
#print axioms trq_heat
#print axioms trq_output_iff
#print axioms trq_move
#print axioms tr_band
#print axioms trq_orbit
#print axioms tr_marks
#print axioms tr_free
#print axioms trq_sup_iff
#print axioms trq_approach_iff
#print axioms trq_unreached
#print axioms trq_columns
#print axioms tre_positive
#print axioms tre_lower
#print axioms tre_counts
#print axioms trm_mark
#print axioms trm_adjoint
#print axioms trm_star
#print axioms trm_cone
#print axioms trm_order_mark
#print axioms trm_bound
#print axioms trm_range
#print axioms trm_decay
#print axioms trm_decay_iff
#print axioms tmh_pair
#print axioms tmh_value
#print axioms tmh_times
#print axioms tmh_cube
#print axioms tmh_compact
#print axioms tmh_other
#print axioms tmh_readings
#print axioms trq_history
#print axioms trq_record
#print axioms trq_examples
#print axioms trm_next
#print axioms trm_onto
#print axioms trm_four_eq
#print axioms trm_order
#print axioms trm_rows
#print axioms trm_sign
#print axioms trm_cell
#print axioms trm_ratio
#print axioms trm_axes
#print axioms trm_inv_pos
#print axioms trm_at
#print axioms trm_cell_iff
#print axioms trm_cell_total
#print axioms trm_cell_unique
#print axioms trm_ratio_total
#print axioms trm_ratio_unique
#print axioms trm_ratio_law
#print axioms trm_cube_move
#print axioms trm_name
#print axioms trm_ratio_move
#print axioms trm_compare
#print axioms trm_pair
#print axioms trm_product
#print axioms trm_cross
#print axioms trq_grow
#print axioms trq_under
#print axioms trq_inside
#print axioms trq_band
#print axioms trq_cut
#print axioms trq_gap_pos
#print axioms trq_limit
#print axioms trq_persist
#print axioms trq_persist_iff
#print axioms trq_history_iff
#print axioms trq_error
#print axioms trq_close
#print axioms trq_close_iff
#print axioms trq_close_marks
#print axioms trq_report
#print axioms trq_build
#print axioms trq_return
#print axioms trs_fresh
#print axioms trs_collect
#print axioms trs_schedule
#print axioms trs_decide
#print axioms trs_cells
#print axioms trs_distinct
#print axioms trs_supply
#print axioms trs_initial
#print axioms trs_avoid
#print axioms trs_six

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

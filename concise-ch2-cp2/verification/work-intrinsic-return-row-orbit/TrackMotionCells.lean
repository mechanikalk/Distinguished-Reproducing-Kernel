import TrackMotionProduct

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
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

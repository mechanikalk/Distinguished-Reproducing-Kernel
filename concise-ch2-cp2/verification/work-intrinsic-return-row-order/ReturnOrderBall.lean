import ReturnOrderStrict
import ReturnOrderMeasure
import ReturnArithmeticCubic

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

/-- Strict unit ball for the recovered Hermitian form. -/
def rball (Q : X → X → Prop) (e o x : X) :=
  ∃ a, ap_value Q e o x x a ∧ ro_less Q e o a e

/-- Closure under scalar contractions from the ordered fixed part,
    allowing all representatives of each image. -/
def rball_closed (Q : X → X → Prop) (e o : X) (S : X → Prop) :=
  ∀ {x t u}, S x → ro_real_square Q e o t → (ro_less Q e o t e ∨ SameRow Q t e) →
    am_mul Q e o t x u → S u

theorem rball_rows (w : rw_marked Q e o f M D P) (h : rball Q e o x)
    (r : SameRow Q x y) : rball Q e o y := by
  obtain ⟨a,xx,lt⟩ := h
  exact ⟨a,ap_compat w xx r r am_refl,lt⟩

theorem rball_origin (w : rw_marked Q e o f M D P) : rball Q e o o :=
  ⟨o,ap_zero w o,(ro_pos_iff w).mp (ro_unit w)⟩

theorem rball_factor (w : rw_marked Q e o f M D P) (st : ro_real_square Q e o t)
    (le : ro_less Q e o t e ∨ SameRow Q t e)
    (lt : ro_less Q e o a e) (m : am_mul Q e o t a b) : ro_less Q e o b e := by
  rcases ro_cases w t with tz|nt
  · exact ro_lt_rows w ((ro_pos_iff w).mp (ro_unit w))
      (am_rev ((am_zero w m).mpr (.inl tz))) am_refl
  have bt := (ro_dilate w ⟨st,nt⟩ m (am_one_right w (ad_axis w m))).mp lt
  exact le.elim (ro_trans w bt) (ro_lt_rows w bt am_refl)

theorem rball_contract (w : rw_marked Q e o f M D P) :
    rball_closed Q e o (rball Q e o) := by
  rintro x t u ⟨a,xx,lt⟩ st le tx
  have rt := ad_axis w tx
  obtain ⟨b,ta,_⟩ := am_total w rt a
  obtain ⟨c,tb,_⟩ := am_total w rt b
  obtain ⟨n,tt,_⟩ := am_total w rt t
  exact ⟨c,aq_norm w xx tx (ro_self w st) tt (am_compose w tt ta tb),
    rball_factor w st le (rball_factor w st le lt ta) tb⟩

/-- Cauchy-Schwarz puts the squared norm of every cross reading
    strictly below the unit, even when one input is the zero row. -/
theorem rball_cross (w : rw_marked Q e o f M D P)
    (hx : rball Q e o x) (hy : rball Q e o y)
    (xy : ap_value Q e o x y c) (yx : ap_value Q e o y x d)
    (cd : am_mul Q e o c d z) : ro_less Q e o z e := by
  obtain ⟨a,xx,ha⟩ := hx
  obtain ⟨b,yy,hb⟩ := hy
  obtain ⟨r,ab,_⟩ := am_total w xx.1 b
  have lt := rball_factor w (ro_diag w xx) (.inl ha) hb ab
  obtain ⟨⟨j,sq,sj⟩,_⟩ := rm_cauchy w xx yy xy yx ab cd
  rcases ro_cases w j with zero|live
  · exact ro_lt_rows w lt (am_rev ((rm_compare w sj sq).1.mpr zero)) am_refl
  exact ro_trans w ⟨j,⟨sq,live⟩,sj⟩ lt

theorem rball_avoid (w : rw_marked Q e o f M D P)
    (hx : rball Q e o x) (hy : rball Q e o y) : ¬ ap_value Q e o x y e :=
  fun xy => ro_strict w (rball_cross w hx hy xy (ap_swap w xy am_star_one) am_one_left) am_refl

/-- For a row outside the open ball the inverse of its diagonal
    value is an allowed contraction. The new cross reading is one. -/
theorem rball_test (w : rw_marked Q e o f M D P) (x : X) :
    rball Q e o x ∨ ∃ t u, ro_real_square Q e o t ∧ (ro_less Q e o t e ∨ SameRow Q t e) ∧
      am_mul Q e o t x u ∧ ap_value Q e o x u e := by
  obtain ⟨a,xx,_⟩ := ap_total w x x
  rcases ro_total w (aq_star w xx xx) am_star_one with ae|lt|gt
  · exact .inr ⟨e,x,(ro_unit w).1,.inr am_refl,am_one_left,ap_compat w xx am_refl am_refl ae⟩
  · exact .inl ⟨a,xx,lt⟩
  have pa := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp (ro_unit w)) gt)
  obtain ⟨t,rt,nt,_,_,ta,_⟩ := am_inverse w xx.1 pa.2
  have st := ro_quot w pa.1 (ro_unit w).1 pa.2 ta
  have te := (ro_dilate w ⟨st,nt⟩ (am_one_right w rt) ta).mp gt
  obtain ⟨u,tx,_⟩ := am_total w rt x
  exact .inr ⟨t,u,st,.inl te,tx,aq_second w xx (ro_self w st) tx ta⟩

theorem rball_greatest (w : rw_marked Q e o f M D P) (closed : rball_closed Q e o S)
    (safe : ∀ {x y}, S x → S y → ¬ ap_value Q e o x y e)
    (hx : S x) : rball Q e o x := by
  rcases rball_test w x with h|⟨t,u,st,te,tx,xu⟩
  · exact h
  exact (safe hx (closed hx st te tx) xu).elim

/-- The zero used to extend the reciprocal table occurs exactly at
    the forbidden cross reading. This equivalence holds on all rows. -/
theorem rball_pole (w : rw_marked Q e o f M D P) (p : ac_partner Q e o x y z) :
    SameRow Q z o ↔ ap_value Q e o x y e := by
  obtain ⟨a,b,c,xy,ab,g,r⟩ := p
  apply Iff.trans (ac_recip_zero w r)
  apply Iff.trans (ac_shift_zero w g)
  exact ⟨fun eb => ap_compat w xy am_refl am_refl
    (an_unique w (an_swap w ab) (an_swap w eb)),
    fun h => (ag_rows w (ap_unique w xy h) am_refl am_refl).mp ab⟩

theorem rball_pole_iff (w : rw_marked Q e o f M D P) :
    ac_partner Q e o x y o ↔ ap_value Q e o x y e := by
  refine ⟨fun h => (rball_pole w h).mp am_refl,?_⟩
  intro xy
  obtain ⟨z,p,_⟩ := (ac_total w x y).2
  exact (ac_move w am_refl am_refl ((rball_pole w p).mpr xy)).2 p

/-- Inspecting only contractions of the input suffices to decide
    membership. This characterization uses the response table. -/
theorem rball_radial (w : rw_marked Q e o f M D P) :
    rball Q e o x ↔ ∀ t u, ro_real_square Q e o t → (ro_less Q e o t e ∨ SameRow Q t e) →
      am_mul Q e o t x u → ¬ ac_partner Q e o x u o := by
  constructor
  · exact fun hx _ _ st le tx p =>
      rball_avoid w hx (rball_contract w hx st le tx) ((rball_pole_iff w).mp p)
  intro h
  rcases rball_test w x with hx|⟨t,u,st,le,tx,xu⟩
  · exact hx
  exact (h t u st le tx ((rball_pole_iff w).mpr xu)).elim

/-- Neither response vanishes on the open ball. The reciprocal
    response satisfies the actual multiplicative inverse law there. -/
theorem rball_regular (w : rw_marked Q e o f M D P)
    (hx : rball Q e o x) (hy : rball Q e o y) :
    (∀ z, ac_compact Q e o x y z → ¬ SameRow Q z o) ∧
    ∀ z, ac_partner Q e o x y z → ¬ SameRow Q z o ∧
      ∃ a b c, ap_value Q e o x y a ∧ IntrinsicSum Q a b o ∧ ac_shift Q e o b c ∧
        am_mul Q e o c z e ∧ am_mul Q e o z c e := by
  constructor
  · rintro z ⟨a,xy,g⟩ zo
    have ea := (ac_shift_zero w g).mp zo
    have sa := ro_difference w am_star_one am_star_zero ea
    have aa := (an_left w ea).mpr (an_swap w ea)
    exact ro_strict w (rball_cross w hx hy xy (ap_swap w xy sa) aa) am_refl
  intro z p
  have nz : ¬ SameRow Q z o := fun h => rball_avoid w hx hy ((rball_pole w p).mp h)
  obtain ⟨a,b,c,xy,ab,g,r⟩ := p
  have cz := r.resolve_left (fun h => nz h.2)
  exact ⟨nz,a,b,c,xy,ab,g,cz,am_reverse w cz⟩

/-- The inverse of two supplies a nonzero interior point. -/
theorem rball_nonzero (w : rw_marked Q e o f M D P) :
    ∃ t, rball Q e o t ∧ ¬ SameRow Q t o := by
  obtain ⟨a,ra,ee,_⟩ := ah_sum w am_unit am_unit
  have ea : ro_less Q e o e a := ⟨e,ro_unit w,ee⟩
  have pa := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp (ro_unit w)) ea)
  obtain ⟨t,rt,nt,_,_,ta,_⟩ := am_inverse w ra pa.2
  have st := ro_quot w pa.1 (ro_unit w).1 pa.2 ta
  have te := (ro_dilate w ⟨st,nt⟩ (am_one_right w rt) ta).mp ea
  obtain ⟨b,tt,_⟩ := am_total w rt t
  have diag := aq_second w (ap_scalar w rt) (ro_self w st) (am_one_right w rt) tt
  exact ⟨t,⟨b,diag,rball_factor w st (.inl te) te tt⟩,nt⟩

/-- The greatest contraction-closed subset avoiding the unit reading.
    Its description also uses just the reciprocal table on each ray. -/
theorem rball_from_rows (h : Concise.ContactInput.rows Q) :
    ∃ e o f M D P, rw_marked Q e o f M D P ∧
      rball Q e o o ∧ ¬ rball Q e o e ∧ (∃ t, rball Q e o t ∧ ¬ SameRow Q t o) ∧
      rball_closed Q e o (rball Q e o) ∧
      (∀ x y, rball Q e o x → rball Q e o y → ¬ ap_value Q e o x y e) ∧
      (∀ S : X → Prop, rball_closed Q e o S →
        (∀ x y, S x → S y → ¬ ap_value Q e o x y e) → ∀ x, S x → rball Q e o x) ∧
      (∀ x y, ac_partner Q e o x y o ↔ ap_value Q e o x y e) ∧
      ∀ x, rball Q e o x ↔ ∀ t u, ro_real_square Q e o t → (ro_less Q e o t e ∨ SameRow Q t e) →
        am_mul Q e o t x u → ¬ ac_partner Q e o x u o := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  exact ⟨e,o,f,M,D,P,w,rball_origin w,fun he => rball_avoid w he he (ap_scalar w am_unit),
    rball_nonzero w,rball_contract w,fun _ _ => rball_avoid w,
    fun _ closed safe _ => rball_greatest w closed (fun {_ _} => safe _ _),
    fun _ _ => rball_pole_iff w,fun _ => rball_radial w⟩

#print axioms rball
#print axioms rball_closed
#print axioms rball_rows
#print axioms rball_origin
#print axioms rball_factor
#print axioms rball_contract
#print axioms rball_cross
#print axioms rball_avoid
#print axioms rball_test
#print axioms rball_greatest
#print axioms rball_pole
#print axioms rball_pole_iff
#print axioms rball_radial
#print axioms rball_regular
#print axioms rball_nonzero
#print axioms rball_from_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

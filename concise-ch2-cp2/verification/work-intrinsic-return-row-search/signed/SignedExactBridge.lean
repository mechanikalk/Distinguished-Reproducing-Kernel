import SignedExactGraph
import SignedExactPlacement
import SignedExactCoherent
import SignedExactOrthogonal
import SignedExactRoots
import SignedBeforeReport

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- Compare a rescaled reading before a paired movement with
    the original reading at its new position. -/
theorem hs_exact_after (m : dr_pair K H J) :
    (∀ x y z, hs_rescale Q e o c K x y z ↔ K x y z) ↔
    ∀ x u y v, H x u → J y v → ∀ z, hs_rescale Q e o c K x y z ↔ K u v z := by
  constructor
  · exact fun same x _ y _ xu yv z => (same x y z).trans (m.2.2 xu yv z).1
  intro moved x y z
  obtain ⟨u,xu⟩ := m.1.1 x
  obtain ⟨v,yv⟩ := m.2.1.1 y
  exact (moved x u y v xu yv z).trans (m.2.2 xu yv z).1.symm

/-- Discharge the standalone scale hypotheses on both faces of
    one marked presentation using the same multiplication. -/
theorem hs_exact_faces (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (c : X) :
    ((∀ x y z, hs_rescale Q e o c K x y z ↔ K x y z) ↔ SameRow Q e c) ∧
    ((∀ x y z, hs_rescale Q e o c L x y z ↔ L x y z) ↔ SameRow Q e c) := by
  have k : ConstantRow K o e := (hs_constant_cells w first second).1.mpr ⟨am_refl,am_refl⟩
  have l : ConstantRow L o e := (hs_constant_cells w first second).2.mpr ⟨am_refl,am_refl⟩
  have move {x y z t : X} (m : am_mul Q e o e t z) :
      (K x y t → K x y z) ∧ (L x y t → L x y z) := by
    have tz := am_congr w am_one_left m am_refl am_refl
    have shift := ac_move w (x := x) (y := y) am_refl am_refl tz
    exact ⟨fun h => (first x y z).mpr (shift.1 ((first x y t).mp h)),
      fun h => (second x y z).mpr (shift.2 ((second x y t).mp h))⟩
  have uk : ∀ i, ConstantRow K o i → SameRow Q e i :=
    fun _ h => ((hs_constant_cells w first second).1.mp h).2
  have ul : ∀ i, ConstantRow L o i → SameRow Q e i :=
    fun _ h => ((hs_constant_cells w first second).2.mp h).2
  exact ⟨hs_exact_return k uk ((hs_exact_iff k uk).mpr (fun _ _ _ _ t m => (move m).1 t)) c,
    hs_exact_return l ul ((hs_exact_iff l ul).mpr (fun _ _ _ _ t m => (move m).2 t)) c⟩

/-- No scalar can be hidden by simultaneous movement on either
    face. The coefficients may start out unrelated. -/
theorem hs_exact_pair (sol : rax_solution Q e K L) :
    ∃ o, ∀ H J, pmv_pair Q H J → ∀ c d,
      ((∀ x u y v, H x u → J y v → ∀ z, hs_rescale Q e o c K x y z ↔ K u v z) ∧
       (∀ x u y v, H x u → J y v → ∀ z, hs_rescale Q e o d L x y z ↔ L u v z)) ↔
        SameRow Q e c ∧ SameRow Q e d := by
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,?_⟩
  intro H J p c d
  obtain ⟨a,b⟩ := hs_orbit_tables sol p
  have ac := (hs_exact_after (Q := Q) (e := e) (o := o) (c := c) a).symm.trans
    (hs_exact_faces w k l c).1
  have bd := (hs_exact_after (Q := Q) (e := e) (o := o) (c := d) b).symm.trans
    (hs_exact_faces w k l d).2
  exact ⟨fun h => ⟨ac.mp h.1,bd.mp h.2⟩,fun h => ⟨ac.mpr h.1,bd.mpr h.2⟩⟩

/-- Feed the standalone unit test into the older cut argument.
    Neither universal invariance of all movements nor a transverse
    witness appears in the input. The geometry is still explicit. -/
theorem hs_exact_depth (zero : Origin (Links K) o) (unit : ConstantRow K o e)
    (one : ∀ i, K o o i → SameRow (Links K) e i)
    (hit : K x y o) (single : ∀ i, K x y i → SameRow (Links K) i o)
    (returned : ∃ c, ∀ i j z, hs_rescale (Links K) e o c K i j z ↔ K i j z)
    (turn : ∀ x, Links K x e →
      ∃ a V, Bridge (Links K) (Links K) V ∧ V x a ∧ Aligned (Links K) e a)
    (joint : hs_rectangle (Links K) e) (g : hs_col_action (Links K) G) (oe : G o e) :
    (∀ d, (∀ i j z, hs_rescale (Links K) e o d K i j z ↔ K i j z) ↔ SameRow (Links K) e d) ∧
    (¬ ∀ t, Aligned (Links K) e t) ∧
    ∀ A B C D E, rd_cut (Links K) A B → rd_cut (Links K) B C →
      rd_cut (Links K) C D → rd_cut (Links K) D E → False := by
  have h := hs_exact_joint zero unit one hit single returned
  exact ⟨h.1,hs_unit_bound (fun _ _ r => r.elim Or.inr Or.inl) zero h.2 turn joint g oe⟩

/-- Reuse the same simultaneous placements for the upper bound.
    The only input about scale is the comparison of the old and new
    tables at the same two-sided unit. No zero reading is specified. -/
theorem hs_exact_bound (F T : X → X → X) (o c : X)
    (left : ∀ y, F o y = F o o) (right : ∀ x, F x o = F o o)
    (many : ¬ ∀ t, t = F o o) (next : T o o = F o o)
    (agree : ∀ i j z, hs_rescale (Links (fun x y t => F x y = t)) (F o o) o c
      (fun x y t => F x y = t) i j z ↔ T i j = z)
    (joint : hs_rectangle (Links (fun x y t => F x y = t)) (F o o))
    (turn : ∀ x, Links (fun i j t => F i j = t) x (F o o) →
      ∃ a V, Bridge (Links (fun i j t => F i j = t)) (Links (fun i j t => F i j = t)) V ∧
        V x a ∧ Aligned (Links (fun i j t => F i j = t)) (F o o) a)
    (g : hs_col_action (Links (fun i j t => F i j = t)) G) (oe : G o (F o o)) :
    let Q := Links (fun i j t => F i j = t)
    c = F o o ∧ (∀ i j, T i j = F i j) ∧ (¬ ∀ t, Aligned Q (F o o) t) ∧
      ∀ A B C D E, rd_cut Q A B → rd_cut Q B C → rd_cut Q C D → rd_cut Q D E → False := by
  intro Q
  obtain ⟨ce,same,zero,_,off⟩ := hs_exact_placement F T o c left right many next agree joint
  have sym : ∀ x y, Q x y → Q y x := fun _ _ r => r.elim Or.inr Or.inl
  exact ⟨ce,same,hs_unit_bound sym zero off turn joint g oe⟩

/-- Compare the entire graph and recover multiplication before
    invoking any placements. Only the upper bound uses the
    simultaneous placements and the additional geometric motions. -/
theorem hs_exact_whole_bound (F T : X → X → X) (o c : X)
    (left : ∀ y, F o y = F o o) (right : ∀ x, F x o = F o o)
    (many : ¬ ∀ t, t = F o o) (next : T o o = F o o)
    (agree : ∀ i j z, hs_scale_table (Links (fun x y t => F x y = t)) (F o o) o c
      (fun x y t => F x y = t) i j z ↔ T i j = z)
    (joint : hs_rectangle (Links (fun x y t => F x y = t)) (F o o))
    (turn : ∀ x, Links (fun i j t => F i j = t) x (F o o) →
      ∃ a V, Bridge (Links (fun i j t => F i j = t)) (Links (fun i j t => F i j = t)) V ∧
        V x a ∧ Aligned (Links (fun i j t => F i j = t)) (F o o) a)
    (g : hs_col_action (Links (fun i j t => F i j = t)) G) (oe : G o (F o o)) :
    let Q := Links (fun i j t => F i j = t)
    let M := am_mul Q (F o o) o
    let P := Links (fun i j t => T i j = t)
    c = F o o ∧ (∀ i j, T i j = F i j) ∧
      (∀ i j k, hs_scale_table Q (F o o) o c M i j k ↔ am_mul P (T o o) o i j k) ∧
      (¬ ∀ t, Aligned Q (F o o) t) ∧
      ∀ A B C D E, rd_cut Q A B → rd_cut Q B C → rd_cut Q C D → rd_cut Q D E → False := by
  intro Q M P
  obtain ⟨ce,same,_,_,zero,_,off,_,_⟩ := hs_exact_whole F T o c left right many next agree
  obtain ⟨_,_,recovered,_⟩ := hs_exact_recover F T o c left right many next agree
  have sym : ∀ x y, Q x y → Q y x := fun _ _ r => r.elim Or.inr Or.inl
  exact ⟨ce,same,recovered,hs_unit_bound sym zero off turn joint g oe⟩

/-- Recover both inputs of the comparison proof from the same marked
    presentation. Take the two roots from its paths, then use reversal
    of scalar products to obtain the common corner with the same name. -/
theorem hs_exact_marked_cycle (w : rw_marked Q e o f M D P) :
    hs_rectangle Q e ∧
    ∃ d u v H J, IntrinsicSum Q e d o ∧ (¬ SameRow Q d e) ∧ am_mul Q e o d d e ∧
      pmv_pair Q H J ∧ H e u ∧ H u d ∧ H d v ∧ H v e ∧
      am_mul Q e o u u d ∧ am_mul Q e o u v e ∧ am_mul Q e o v u e ∧
      (¬ SameRow Q u v) ∧ (¬ SameRow Q u e) ∧ (¬ SameRow Q u d) ∧
      (¬ SameRow Q v e) ∧ (¬ SameRow Q v d) ∧
      ∀ x z, (∃ s t r, am_mul Q e o u x s ∧ am_mul Q e o u s t ∧
        am_mul Q e o u t r ∧ am_mul Q e o u r z) ↔ SameRow Q x z := by
  have reflect : ∀ H J, pmv_pair Q H J → sc_pair Q H J := fun _ _ h => am_exact w h
  have zero := ra_origin w
  have live : ¬ Origin Q e := fun z => am_one_live w ((am_is_zero w).mp z)
  have unit : ∀ x y, am_mul Q e o e x y ↔ SameRow Q x y := fun x y =>
    ⟨fun h => am_congr w am_one_left h am_refl am_refl,
      fun r => am_move w am_one_left am_refl am_refl r⟩
  have joint : hs_rectangle Q e := by
    apply (hs_exact_roots w.1 reflect zero live unit).mpr
    intro a b ea eb
    rcases w.2.2.2.2.2.2.2.2 a ea with z|⟨H,J,u,_,_,h,eu,ua,_⟩
    · exact .inl ((am_is_zero w).mpr z)
    rcases w.2.2.2.2.2.2.2.2 b eb with z|⟨A,B,p,_,_,g,ep,pb,_⟩
    · exact .inr (.inl ((am_is_zero w).mpr z))
    obtain ⟨t,pt⟩ := h.1.1 p
    have up : am_mul Q e o u p t := .inr ⟨H,J,h,eu,pt⟩
    exact .inr (.inr ⟨u,p,t,hs_exact_live_image zero live h eu,
      hs_exact_live_image zero live g ep,.inr ⟨H,J,h,eu,ua⟩,.inr ⟨A,B,g,ep,pb⟩,
      up,ah_reverse w ((am_exact w g).1.aligned ep) up⟩)
  obtain ⟨d,ed,_⟩ := (an_group w).inverse e
  have square : am_mul Q e o d d e := (an_left w ed).mpr (an_swap w ed)
  have diff : ¬ SameRow Q d e := fun r => an_distinct w ed (am_rev r)
  obtain ⟨u,v,H,J,cycle⟩ := hs_exact_quarter w.1 reflect zero live unit joint square diff
  exact ⟨joint,d,u,v,H,J,ed,diff,square,cycle⟩

/-- The row sentence alone supplies the placements and the half turn
    at one and the same mark. Keep the exact fourfold action on all rows. -/
theorem hs_exact_row_cycle (h : Concise.ContactInput.rows Q) :
    ∃ e o d u v H J, Origin Q o ∧ hs_rectangle Q e ∧
      IntrinsicSum Q e d o ∧ (¬ SameRow Q d e) ∧ am_mul Q e o d d e ∧
      pmv_pair Q H J ∧ H e u ∧ H u d ∧ H d v ∧ H v e ∧
      am_mul Q e o u u d ∧ am_mul Q e o u v e ∧ am_mul Q e o v u e ∧
      (¬ SameRow Q u v) ∧ (¬ SameRow Q u e) ∧ (¬ SameRow Q u d) ∧
      (¬ SameRow Q v e) ∧ (¬ SameRow Q v d) ∧
      ∀ x z, (∃ s t r, am_mul Q e o u x s ∧ am_mul Q e o u s t ∧
        am_mul Q e o u t r ∧ am_mul Q e o u r z) ↔ SameRow Q x z := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  obtain ⟨joint,d,u,v,H,J,rest⟩ := hs_exact_marked_cycle w
  exact ⟨e,o,d,u,v,H,J,ra_origin w,joint,rest⟩

/-- Start at the original named input. Keep the same witnesses for
    the two tables, the placements, the cycle and the contact cuts. -/
theorem hs_exact_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f K L d u v H J, rax_solution Q e K L ∧ Origin Q o ∧ hs_rectangle Q e ∧
      IntrinsicSum Q e d o ∧ (¬ SameRow Q d e) ∧ am_mul Q e o d d e ∧
      pmv_pair Q H J ∧ H e u ∧ H u d ∧ H d v ∧ H v e ∧
      am_mul Q e o u u d ∧ am_mul Q e o u v e ∧ am_mul Q e o v u e ∧
      (¬ SameRow Q u v) ∧ (¬ SameRow Q u e) ∧ (¬ SameRow Q u d) ∧
      (¬ SameRow Q v e) ∧ (¬ SameRow Q v d) ∧
      (∀ x z, (∃ s t r, am_mul Q e o u x s ∧ am_mul Q e o u s t ∧
        am_mul Q e o u t r ∧ am_mul Q e o u r z) ↔ SameRow Q x z) ∧
      rd_cut Q (fun _ => True) (Q e) ∧
      rd_cut Q (Q e) (fun x => Q e x ∧ Q f x) ∧
      rd_cut Q (fun x => Q e x ∧ Q f x) (fun _ => False) ∧
      ∀ I J U V W, rd_cut Q I J → rd_cut Q J U → rd_cut Q U V → ¬ rd_cut Q V W := by
  have rows := (rw_joint.mp (op_prior.mpr h)).1
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp rows
  obtain ⟨K,L,obs⟩ := rax_exists w
  have sol : rax_solution Q e K L := rax_recover.mpr ⟨⟨o,f,M,D,P,w⟩,obs⟩
  obtain ⟨joint,d,u,v,H,J,ed,diff,square,p,eu,ud,dv,ve,uu,uv,vu,a,b,c,g,k,back⟩ :=
    hs_exact_marked_cycle w
  obtain ⟨r,s,t⟩ := rd_three w
  exact ⟨e,o,f,K,L,d,u,v,H,J,sol,ra_origin w,joint,ed,diff,square,p,eu,ud,dv,ve,
    uu,uv,vu,a,b,c,g,k,back,r,s,t,fun _ _ _ _ _ => rd_no_four w⟩

open PencilMoves (zero_axis)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- Even Start alone has a nontrivial involution. Transport its
    product on the scalar axis to multiplication by paired motions. -/
theorem hs_exact_start_sign (st : Start Q e f o) :
    ∃ d, am_mul Q e o d d e ∧ ¬ SameRow Q d e := by
  have p := st.1.spine
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨d,neg⟩ := ops.solve p.origin (a := e) (.inl rfl) (zero_axis p.origin)
  obtain ⟨sq,ne⟩ := joint_degree_minus p neg
  have rd := (product_axes sq).1
  obtain ⟨b,g⟩ := pure_axis_pair st rd (Temperature.live_right p sq p.unit)
  exact ⟨d,.inr ⟨_,_,pmv_of g,RightScale.axis p (p.unit_left rd),RightScale.axis p sq⟩,
    fun r => ne (radial_row_pin p rd r)⟩

theorem hs_exact_start_unit (st : Start Q e f o) :
    ∀ x y, am_mul Q e o e x y ↔ SameRow Q x y := by
  have p := st.1.spine
  have sym : ∀ x y, Q x y → Q y x := fun _ _ => p.symmetric
  have unit : ∀ x y, am_mul Q e o e x y ↔ SameRow Q x y := by
    intro x y
    constructor
    · rintro (⟨eo,_⟩|⟨H,J,m,ee,xy⟩)
      · exact (p.unit (fun t et => p.origin t ((eo t).mp et))).elim
      exact pmv_fixed sym (still_weak_axis (pure_axis st)) (pure_axis_outside st) m ee xy
    exact fun r => hs_exact_alias (fun _ => Iff.rfl) r am_one_left
  exact unit

/-- A Start already supplies the order of the mixed products.
    This leaves precisely the axial root condition. -/
theorem hs_exact_start_placements (st : Start Q e f o) :
    hs_rectangle Q e ↔ cor_roots Q e f := by
  have p := st.1.spine
  have sym : ∀ x y, Q x y → Q y x := fun _ _ => p.symmetric
  have reflect : ∀ H J, pmv_pair Q H J → sc_pair Q H J := fun _ _ => pure_axis_reflect st
  apply (hs_exact_roots sym reflect p.origin p.unit (hs_exact_start_unit st)).trans
  constructor
  · intro roots a ra
    rcases roots a a (rw_align ra) (rw_align ra) with z|z|⟨u,_,_,nu,_,uu,_⟩
    · obtain rfl := p.pin z
      exact ⟨_,p.times_zero_left (zero_axis p.origin)⟩
    · obtain rfl := p.pin z
      exact ⟨_,p.times_zero_left (zero_axis p.origin)⟩
    obtain ⟨H,J,h,eu,ua⟩ := uu.resolve_left (fun r => nu r.1)
    have m := pure_axis_reflect st h
    exact ⟨u,sc_product p m eu ((p.aligned_axis u).mp (m.1.aligned eu)) ua⟩
  intro roots a b ea eb
  have ra := (p.aligned_axis a).mp ea
  have rb := (p.aligned_axis b).mp eb
  rcases p.split ra with z|na
  · exact .inl z
  rcases p.split rb with z|nb
  · exact .inr (.inl z)
  obtain ⟨u,uu⟩ := roots a ra
  obtain ⟨v,vv⟩ := roots b rb
  have ru := (product_axes uu).1
  have rv := (product_axes vv).1
  obtain ⟨_,h⟩ := pure_axis_pair st ru (Temperature.live_right p uu na)
  obtain ⟨_,g⟩ := pure_axis_pair st rv (Temperature.live_right p vv nb)
  obtain ⟨t,uv⟩ := p.product ru rv
  have eu := RightScale.axis p (p.unit_left ru)
  have ev := RightScale.axis p (p.unit_left rv)
  exact .inr (.inr ⟨u,v,t,hs_exact_live_image p.origin p.unit (pmv_of h) eu,
    hs_exact_live_image p.origin p.unit (pmv_of g) ev,
    .inr ⟨_,_,pmv_of h,eu,RightScale.axis p uu⟩,.inr ⟨_,_,pmv_of g,ev,RightScale.axis p vv⟩,
    .inr ⟨_,_,pmv_of h,eu,RightScale.axis p (cx_ab st uv)⟩,
    .inr ⟨_,_,pmv_of g,ev,RightScale.axis p uv⟩⟩)

/-- On the returned table the placement test splits into two
    simultaneous requirements. The mid-turn test alone is insufficient
    for this derivation. -/
theorem hs_exact_return_placements (r : ReturnsAt K e f o) :
    hs_rectangle (Links K) e ↔
      (∃ u, mi_quarter r.spine u) ∧
      ∀ x, ∃ w, Temperature.Response K e f x 3 2 w := by
  have st := dual_tests_start.mp (links_tests r.datum)
  have eq := (ordered_cycle_products r).trans (mi_quarter_full r).symm
  exact (hs_exact_start_placements st).trans ((script_sign_squares_iff r).symm.trans
    ((positive_cycle_iff r).trans ⟨fun h => ⟨eq.mp h.1,h.2⟩,fun h => ⟨eq.mpr h.1,h.2⟩⟩))

/-- Combine an existing Start with its scalar root condition.
    No choice of a sign or of a quarter turn is an input. -/
theorem hs_exact_start_cycle (st : Start Q e f o) (roots : cor_roots Q e f) :
    ∃ d u v H J, (¬ SameRow Q d e) ∧ am_mul Q e o d d e ∧
      pmv_pair Q H J ∧ H e u ∧ H u d ∧ H d v ∧ H v e ∧
      am_mul Q e o u u d ∧ am_mul Q e o u v e ∧ am_mul Q e o v u e ∧
      (¬ SameRow Q u v) ∧ (¬ SameRow Q u e) ∧ (¬ SameRow Q u d) ∧
      (¬ SameRow Q v e) ∧ (¬ SameRow Q v d) ∧
      ∀ x z, (∃ s t r, am_mul Q e o u x s ∧ am_mul Q e o u s t ∧
        am_mul Q e o u t r ∧ am_mul Q e o u r z) ↔ SameRow Q x z := by
  have p := st.1.spine
  have sym : ∀ x y, Q x y → Q y x := fun _ _ => p.symmetric
  have unit := hs_exact_start_unit st
  obtain ⟨d,sq,ne⟩ := hs_exact_start_sign st
  obtain ⟨u,v,H,J,rest⟩ := hs_exact_quarter sym (fun _ _ => pure_axis_reflect st)
    p.origin p.unit unit ((hs_exact_start_placements st).mpr roots) sq ne
  exact ⟨d,u,v,H,J,ne,sq,rest⟩

/-- Existence on some carrier. The choice of carrier comes from
    the earlier existence theorem for the named formal input. -/
theorem hs_exact_witness :
    ∃ (Y : Type) (R : Y → Y → Prop) (e o d u v : Y) (H J : Y → Y → Prop)
        (K L : Y → Y → Y → Prop),
      Concise.ContactInput.datum R ∧ rax_solution R e K L ∧ Origin R o ∧ hs_rectangle R e ∧
      IntrinsicSum R e d o ∧ (¬ SameRow R d e) ∧ am_mul R e o d d e ∧
      pmv_pair R H J ∧ H e u ∧ H u d ∧ H d v ∧ H v e ∧
      am_mul R e o u u d ∧ am_mul R e o u v e ∧ am_mul R e o v u e ∧
      (¬ SameRow R u v) ∧ (¬ SameRow R u e) ∧ (¬ SameRow R u d) ∧
      (¬ SameRow R v e) ∧ (¬ SameRow R v d) := by
  obtain ⟨Y,R,h⟩ := sgl_exists
  obtain ⟨e,o,_,K,L,d,u,v,H,J,sol,zero,joint,ed,ne,sq,p,eu,ud,dv,ve,uu,uv,vu,
      a,b,c,g,k,_⟩ := hs_exact_datum h
  exact ⟨Y,R,e,o,d,u,v,H,J,K,L,h,sol,zero,joint,ed,ne,sq,p,eu,ud,dv,ve,uu,uv,vu,
    a,b,c,g,k⟩

#print axioms hs_exact_after
#print axioms hs_exact_faces
#print axioms hs_exact_pair
#print axioms hs_exact_depth
#print axioms hs_exact_bound
#print axioms hs_exact_whole_bound
#print axioms hs_exact_marked_cycle
#print axioms hs_exact_row_cycle
#print axioms hs_exact_datum
#print axioms hs_exact_start_sign
#print axioms hs_exact_start_unit
#print axioms hs_exact_start_placements
#print axioms hs_exact_return_placements
#print axioms hs_exact_start_cycle
#print axioms hs_exact_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

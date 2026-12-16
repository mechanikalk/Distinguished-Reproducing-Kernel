import ReturnArithmeticForm
import ReturnArithmeticCommutative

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

/-! Two responses computed from the same reading of a row. We choose
    exponent three here. Its necessity is a separate question. -/

variable {n : X}

def ac_shift (Q : X → X → Prop) (e o a z : X) :=
  ∃ b c, IntrinsicSum Q e a b ∧ am_mul Q e o b b c ∧ am_mul Q e o b c z

/-- The reciprocal takes the zero row to the zero row. -/
def ac_recip (Q : X → X → Prop) (e o a z : X) :=
  (SameRow Q a o ∧ SameRow Q z o) ∨ am_mul Q e o a z e

/-- The compact response (1 + ⟨x,y⟩)³. -/
def ac_compact (Q : X → X → Prop) (e o x y z : X) :=
  ∃ a, ap_value Q e o x y a ∧ ac_shift Q e o a z

/-- The reciprocal response 1/(1 − ⟨x,y⟩)³, extended by zero. -/
def ac_partner (Q : X → X → Prop) (e o x y z : X) :=
  ∃ a b c, ap_value Q e o x y a ∧ IntrinsicSum Q a b o ∧
    ac_shift Q e o b c ∧ ac_recip Q e o c z

theorem ac_recip_total (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) :
    ∃ z, ac_recip Q e o a z := by
  rcases ag_classify w a with h|⟨k,h⟩
  · exact ⟨o,.inl ⟨(am_is_zero w).mp h,am_refl⟩⟩
  obtain ⟨z,_,_,_,az,_⟩ := am_inverse w ra (fun r => ra_origin w k ((r k).mp h))
  exact ⟨z,.inr az⟩

theorem ac_recip_zero (w : rw_marked Q e o f M D P) (h : ac_recip Q e o a z) :
    SameRow Q z o ↔ SameRow Q a o := by
  rcases h with ⟨ao,zo⟩|m
  · exact ⟨fun _ => ao,fun _ => zo⟩
  have nz := fun r => am_one_live w ((am_zero w m).mpr r)
  exact ⟨fun r => (nz (.inr r)).elim,fun r => (nz (.inl r)).elim⟩

theorem ac_recip_unique (w : rw_marked Q e o f M D P)
    (h : ac_recip Q e o a z) (k : ac_recip Q e o b t) (ab : SameRow Q a b) :
    SameRow Q z t := by
  rcases h with ⟨ao,zo⟩|m
  · exact am_trans zo (am_rev ((ac_recip_zero w k).mpr (am_trans (am_rev ab) ao)))
  have na : ¬ SameRow Q a o := fun r => am_one_live w ((am_zero w m).mpr (.inl r))
  have mt := k.resolve_left (fun r => na (am_trans ab r.1))
  exact (am_cancel w na m (am_move w mt (am_rev ab) am_refl am_refl)).mpr am_refl

theorem ac_shift_total (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) :
    ∃ z, ac_shift Q e o a z ∧ Aligned Q e z := by
  obtain ⟨b,ab⟩ := (an_group w).reversible.total e a
  have rb := an_sum_axis w am_unit ra ab
  obtain ⟨c,bc,_⟩ := am_total w rb b
  obtain ⟨z,cz,_⟩ := am_total w rb c
  exact ⟨z,⟨b,c,ab,bc,cz⟩,am_closed w cz (am_closed w bc rb)⟩

theorem ac_shift_unique (w : rw_marked Q e o f M D P)
    (h : ac_shift Q e o a z) (k : ac_shift Q e o b t) (ab : SameRow Q a b) :
    SameRow Q z t := by
  obtain ⟨_,_,g,m,p⟩ := h
  obtain ⟨_,_,i,n,q⟩ := k
  have r := (an_group w).single ((ag_rows w am_refl ab am_refl).mp g) i
  exact am_congr w p q r (am_congr w m n r r)

theorem ac_shift_zero (w : rw_marked Q e o f M D P) (h : ac_shift Q e o a z) :
    SameRow Q z o ↔ IntrinsicSum Q e a o := by
  obtain ⟨b,c,s,m,p⟩ := h
  constructor
  · intro zo
    have bo : SameRow Q b o := ((am_zero w p).mp zo).elim id
      (fun co => ((am_zero w m).mp co).elim id id)
    exact (ag_rows w am_refl am_refl bo).mp s
  exact fun h => (am_zero w p).mpr (.inl ((an_group w).single s h))

theorem ac_compact_unique (w : rw_marked Q e o f M D P)
    (h : ac_compact Q e o x y z) (k : ac_compact Q e o x y t) : SameRow Q z t := by
  obtain ⟨_,a,g⟩ := h
  obtain ⟨_,b,i⟩ := k
  exact ac_shift_unique w g i (ap_unique w a b)

theorem ac_partner_unique (w : rw_marked Q e o f M D P)
    (h : ac_partner Q e o x y z) (k : ac_partner Q e o x y t) : SameRow Q z t := by
  obtain ⟨_,_,_,a,s,g,p⟩ := h
  obtain ⟨_,_,_,b,r,i,q⟩ := k
  have neg := an_unique w ((ag_rows w (ap_unique w a b) am_refl am_refl).mp s) r
  exact ac_recip_unique w p q (ac_shift_unique w g i neg)

theorem ac_total (w : rw_marked Q e o f M D P) (x y : X) :
    (∃ z, ac_compact Q e o x y z ∧ ∀ t, ac_compact Q e o x y t → SameRow Q t z) ∧
    (∃ z, ac_partner Q e o x y z ∧ ∀ t, ac_partner Q e o x y t → SameRow Q t z) := by
  obtain ⟨a,p,_⟩ := ap_total w x y
  obtain ⟨b,ab,_⟩ := (an_group w).inverse a
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨z,g,_⟩ := ac_shift_total w p.1
  obtain ⟨c,i,rc⟩ := ac_shift_total w (am_closed w ((an_left w en).mpr ab) p.1)
  obtain ⟨t,q⟩ := ac_recip_total w rc
  have h : ac_compact Q e o x y z := ⟨a,p,g⟩
  have k : ac_partner Q e o x y t := ⟨a,b,c,p,ab,i,q⟩
  exact ⟨⟨z,h,fun _ r => ac_compact_unique w r h⟩,⟨t,k,fun _ r => ac_partner_unique w r k⟩⟩

theorem ac_contacts (w : rw_marked Q e o f M D P) (p : ap_value Q e o x y a)
    (en : IntrinsicSum Q e n o) : (Q x y ↔ Q a e) ∧ (po_flip Q o x y ↔ Q a n) := by
  obtain ⟨t,yt,_⟩ := (an_group w).inverse y
  exact ⟨ap_contact p,(rb_hit w.1 (an_map w).1 yt x).trans (p.2 ((an_left w en).mpr yt))⟩

theorem ac_level (w : rw_marked Q e o f M D P) (ra : Aligned Q e a)
    (rb : Aligned Q e b) (bt : Q b t) : SameRow Q a b ↔ Q a t :=
  ⟨fun r => (r t).mpr bt,fun h => rw_touch w.2.2.2.2.2.2.2 ra rb h bt⟩

theorem ac_compact_zero (w : rw_marked Q e o f M D P)
    (h : ac_compact Q e o x y z) :
    (Q e e → (SameRow Q z o ↔ po_flip Q o x y)) ∧
    (¬ Q e e → (SameRow Q z o ↔ Q x y)) := by
  obtain ⟨a,p,g⟩ := h
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  have zero : SameRow Q z o ↔ SameRow Q a n := (ac_shift_zero w g).trans
    ⟨fun s => an_unique w s en,fun r => (ag_rows w am_refl r am_refl).mpr en⟩
  have read := ac_contacts w p en
  have rn := (an_axis w en).1
  exact ⟨fun loop => zero.trans ((ac_level w p.1 rn
    (((an_map w).1.2.2 en en).mp loop)).trans read.2.symm),
    fun off => zero.trans ((ac_level w p.1 rn
      ((an_contact w en).resolve_left off)).trans read.1.symm)⟩

theorem ac_partner_zero (w : rw_marked Q e o f M D P)
    (h : ac_partner Q e o x y z) :
    (Q e e → (SameRow Q z o ↔ Q x y)) ∧
    (¬ Q e e → (SameRow Q z o ↔ po_flip Q o x y)) := by
  obtain ⟨a,b,c,p,s,g,q⟩ := h
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  have zero : SameRow Q z o ↔ SameRow Q a e := (ac_recip_zero w q).trans
    ((ac_shift_zero w g).trans ⟨fun h => an_unique w (an_swap w s) (an_swap w h),
      fun r => (ag_rows w r am_refl am_refl).mp s⟩)
  have read := ac_contacts w p en
  exact ⟨fun loop => zero.trans ((ac_level w p.1 am_unit loop).trans read.1.symm),
    fun off => zero.trans ((ac_level w p.1 am_unit
      (w.1 _ _ ((an_contact w en).resolve_left off))).trans read.2.symm)⟩

theorem ac_unit (w : rw_marked Q e o f M D P) (p : ap_value Q e o x y o) :
    ac_compact Q e o x y e ∧ ac_partner Q e o x y e := by
  have zero := (an_group w).reversible.zero (ra_origin w)
  have g : ac_shift Q e o o e := ⟨e,e,(zero e).2,am_one_left,am_one_left⟩
  exact ⟨⟨o,p,g⟩,⟨o,o,e,p,(zero o).1,g,.inr am_one_left⟩⟩

/-- The edge decoder tests whether an output has a constant row.
    The blank column fixes that constant to the unit row. -/
theorem ac_decode (w : rw_marked Q e o f M D P) {V : X → X → Prop}
    (sym : ∀ x y, V x y → V y x) (blank : ∀ x, Origin V x → Origin Q x)
    (all : ∀ x y, ∃ z, K x y z ∧ ∀ t, K x y t → SameRow Q t z)
    (unit : ∀ {x y}, ap_value Q e o x y o → K x y e)
    (level : ∀ {x y z}, K x y z → (SameRow Q z o ↔ V x y)) :
    Equivalent V (Links K) := by
  have dir : Equivalent V (KernelEdges K) := by
    intro x y
    constructor
    · intro h
      obtain ⟨z,k,_⟩ := all x y
      have zo := (level k).mpr h
      exact ⟨z,e,k,fun t => unit (ap_compat w (ap_zero w t) (am_rev zo) am_refl am_refl)⟩
    rintro ⟨z,t,k,c⟩
    apply (level k).mp
    apply (am_is_zero w).mp
    apply blank z
    intro b hit
    obtain ⟨_,_,one⟩ := all z o
    have et := am_trans (one e (unit (ap_null w (ra_origin w) z))) (am_rev (one t (c o)))
    exact am_one_live w (am_trans et ((level (c b)).mpr hit))
  exact fun x y => ⟨fun h => .inl ((dir x y).mp h),
    fun h => h.elim (dir x y).mpr (fun k => sym _ _ ((dir y x).mpr k))⟩

theorem ac_links (w : rw_marked Q e o f M D P) :
    (Q e e → Equivalent Q (Links (ac_partner Q e o)) ∧
      Equivalent (po_flip Q o) (Links (ac_compact Q e o))) ∧
    (¬ Q e e → Equivalent Q (Links (ac_compact Q e o)) ∧
      Equivalent (po_flip Q o) (Links (ac_partner Q e o))) := by
  have p := an_map w
  have sym : ∀ x y, po_flip Q o x y → po_flip Q o y x := by
    rintro x y ⟨t,yt,xt⟩
    obtain ⟨u,xu⟩ := p.1.1.1 x
    exact ⟨u,xu,w.1 _ _ ((p.1.2.2 xu (p.2 yt)).mp xt)⟩
  have blank : ∀ x, Origin (po_flip Q o) x → Origin Q x := by
    intro x ox y xy
    obtain ⟨t,yt⟩ := p.1.1.1 y
    exact ox t ⟨y,p.2 yt,xy⟩
  have ca := fun x y => (ac_total w x y).1
  have pa := fun x y => (ac_total w x y).2
  have cu {x y} (a : ap_value Q e o x y o) := (ac_unit w a).1
  have pu {x y} (a : ap_value Q e o x y o) := (ac_unit w a).2
  exact ⟨fun loop => ⟨ac_decode w w.1 (fun _ h => h) pa pu (fun k => (ac_partner_zero w k).1 loop),
    ac_decode w sym blank ca cu (fun k => (ac_compact_zero w k).1 loop)⟩,
    fun off => ⟨ac_decode w w.1 (fun _ h => h) ca cu (fun k => (ac_compact_zero w k).2 off),
    ac_decode w sym blank pa pu (fun k => (ac_partner_zero w k).2 off)⟩⟩

theorem ac_star_product (w : rw_marked Q e o f M D P)
    (sa : am_star Q e o a x) (sb : am_star Q e o b y)
    (ab : am_mul Q e o a b c) (xy : am_mul Q e o x y z) : am_star Q e o c z := by
  obtain ⟨t,yx,_⟩ := am_total w (am_star_axis w (am_star_rev w sb)) x
  exact am_star_move w (am_anti w sa sb ab yx) am_refl (az_commute w (ap_star_add w) yx xy)

theorem ac_star_shift (w : rw_marked Q e o f M D P)
    (s : am_star Q e o a b) (g : ac_shift Q e o a z) (h : ac_shift Q e o b t) :
    am_star Q e o z t := by
  obtain ⟨_,_,i,m,p⟩ := g
  obtain ⟨_,_,j,n,q⟩ := h
  have r := ap_star_add w am_star_one s i j
  exact ac_star_product w r (ac_star_product w r r m n) p q

theorem ac_star_recip (w : rw_marked Q e o f M D P)
    (s : am_star Q e o a b) (p : ac_recip Q e o a z) (q : ac_recip Q e o b t) :
    am_star Q e o z t := by
  rcases p with ⟨ao,zo⟩|m
  · exact .inl ⟨zo,(ac_recip_zero w q).mpr (am_star_congr w s am_star_zero ao)⟩
  obtain ⟨u,ru,r,_⟩ := am_star_total w (ad_axis w (am_reverse w m))
  obtain ⟨v,ub,_⟩ := am_total w ru b
  have ve := am_star_congr w (am_anti w s r m ub) am_star_one am_refl
  have bu := am_reverse w (am_move w ub am_refl am_refl ve)
  exact am_star_move w r am_refl (ac_recip_unique w (.inr bu) q am_refl)

theorem ac_swap (w : rw_marked Q e o f M D P)
    (h : ap_value Q e o x y a) (k : ap_value Q e o y x b) : am_star Q e o a b := by
  obtain ⟨_,_,s,_⟩ := am_star_total w h.1
  exact am_star_move w s am_refl (ap_unique w (ap_swap w h s) k)

theorem ac_hermitian (w : rw_marked Q e o f M D P) :
    (∀ {x y z t}, ac_compact Q e o x y z → ac_compact Q e o y x t → am_star Q e o z t) ∧
    (∀ {x y z t}, ac_partner Q e o x y z → ac_partner Q e o y x t → am_star Q e o z t) := by
  constructor
  · rintro x y z t ⟨_,a,g⟩ ⟨_,b,h⟩
    exact ac_star_shift w (ac_swap w a b) g h
  rintro x y z t ⟨_,_,_,a,i,g,p⟩ ⟨_,_,_,b,j,h,q⟩
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  have s := ac_star_product w (an_self w en) (ac_swap w a b)
    ((an_left w en).mpr i) ((an_left w en).mpr j)
  exact ac_star_recip w (ac_star_shift w s g h) p q

/-- Negating one argument exchanges the compact response with the
    reciprocal of the other response, including at the zero row. -/
theorem ac_duality (w : rw_marked Q e o f M D P) (xu : IntrinsicSum Q x u o)
    (h : ac_compact Q e o u y z) (k : ac_partner Q e o x y t) :
    ac_recip Q e o z t := by
  obtain ⟨d,v,g⟩ := h
  obtain ⟨a,b,c,p,s,i,q⟩ := k
  obtain ⟨l,ad⟩ := (an_group w).reversible.total a d
  have lo := ap_unique w (ap_add w p v xu ad) (ap_zero w y)
  have db := an_unique w ((ag_rows w am_refl am_refl lo).mp ad) s
  have zc := ac_shift_unique w g i db
  rcases q with ⟨co,tt⟩|m
  · exact .inl ⟨am_trans zc co,tt⟩
  exact .inr (am_move w m (am_rev zc) am_refl am_refl)

theorem ac_move (w : rw_marked Q e o f M D P)
    (xu : SameRow Q x u) (yv : SameRow Q y v) (zt : SameRow Q z t) :
    (ac_compact Q e o x y z → ac_compact Q e o u v t) ∧
    (ac_partner Q e o x y z → ac_partner Q e o u v t) := by
  constructor
  · rintro ⟨a,p,b,c,s,m,r⟩
    exact ⟨a,ap_compat w p xu yv am_refl,b,c,s,m,am_move w r am_refl am_refl zt⟩
  rintro ⟨a,b,c,p,s,g,q⟩
  refine ⟨a,b,c,ap_compat w p xu yv am_refl,s,g,?_⟩
  rcases q with ⟨co,zo⟩|r
  · exact .inl ⟨co,am_trans (am_rev zt) zo⟩
  exact .inr (am_move w r am_refl zt am_refl)

theorem ac_dual_iff (w : rw_marked Q e o f M D P) (xu : IntrinsicSum Q x u o)
    (h : ac_compact Q e o u y z) : ac_partner Q e o x y t ↔ ac_recip Q e o z t := by
  refine ⟨ac_duality w xu h,?_⟩
  intro q
  obtain ⟨v,k,_⟩ := (ac_total w x y).2
  have vt := ac_recip_unique w (ac_duality w xu h k) q am_refl
  exact (ac_move w am_refl am_refl vt).2 k

theorem ac_vanish (w : rw_marked Q e o f M D P) :
    (Q e e → (∀ x y, ac_partner Q e o x y o ↔ Q x y) ∧
      (∀ x y, ac_compact Q e o x y o ↔ po_flip Q o x y)) ∧
    (¬ Q e e → (∀ x y, ac_compact Q e o x y o ↔ Q x y) ∧
      (∀ x y, ac_partner Q e o x y o ↔ po_flip Q o x y)) := by
  have first (x y z : X) (h : ac_compact Q e o x y z) :
      ac_compact Q e o x y o ↔ SameRow Q z o :=
    ⟨fun k => ac_compact_unique w h k,fun r => (ac_move w am_refl am_refl r).1 h⟩
  have second (x y z : X) (h : ac_partner Q e o x y z) :
      ac_partner Q e o x y o ↔ SameRow Q z o :=
    ⟨fun k => ac_partner_unique w h k,fun r => (ac_move w am_refl am_refl r).2 h⟩
  constructor
  · intro loop
    constructor
    · intro x y
      obtain ⟨z,h,_⟩ := (ac_total w x y).2
      exact (second x y z h).trans ((ac_partner_zero w h).1 loop)
    intro x y
    obtain ⟨z,h,_⟩ := (ac_total w x y).1
    exact (first x y z h).trans ((ac_compact_zero w h).1 loop)
  intro off
  constructor
  · intro x y
    obtain ⟨z,h,_⟩ := (ac_total w x y).1
    exact (first x y z h).trans ((ac_compact_zero w h).2 off)
  intro x y
  obtain ⟨z,h,_⟩ := (ac_total w x y).2
  exact (second x y z h).trans ((ac_partner_zero w h).2 off)

theorem ac_disjoint (w : rw_marked Q e o f M D P)
    (h : ac_compact Q e o x y o) : ¬ ac_partner Q e o x y o := by
  obtain ⟨a,p,g⟩ := h
  rintro ⟨b,c,d,q,bc,i,r⟩
  have ea := (ac_shift_zero w g).mp am_refl
  have ec := (ac_shift_zero w i).mp ((ac_recip_zero w r).mp am_refl)
  have be := an_unique w (an_swap w bc) (an_swap w ec)
  exact an_not_two w ((ag_rows w am_refl (am_trans (ap_unique w p q) be) am_refl).mp ea)

theorem ac_marks (w : rw_marked Q e o f M D P) :
    ac_partner Q e o e e o ∧ ¬ ac_compact Q e o e e o := by
  have p : ac_partner Q e o e e o := by
    rcases rt_decide w with loop|off
    · exact (((ac_vanish w).1 loop).1 e e).mpr loop
    exact (((ac_vanish w).2 off).2 e e).mpr ((an_flip w).1.mpr off)
  exact ⟨p,fun h => ac_disjoint w h p⟩

/-- Row input alone supplies both evaluations. The mark decides
    which one returns the original incidence under edge decoding. -/
theorem ac_from_rows (h : Concise.ContactInput.rows Q) :
    ∃ e o, Origin Q o ∧ ¬ SameRow Q e o ∧ (Q e e ∨ ¬ Q e e) ∧
      (ac_partner Q e o e e o ∧ ¬ ac_compact Q e o e e o) ∧
      (∀ x y,
        (∃ z, ac_compact Q e o x y z ∧ ∀ t, ac_compact Q e o x y t → SameRow Q t z) ∧
        (∃ z, ac_partner Q e o x y z ∧ ∀ t, ac_partner Q e o x y t → SameRow Q t z)) ∧
      (∀ {x y z t}, ac_compact Q e o x y z → ac_compact Q e o y x t → am_star Q e o z t) ∧
      (∀ {x y z t}, ac_partner Q e o x y z → ac_partner Q e o y x t → am_star Q e o z t) ∧
      (∀ {x u y z t}, IntrinsicSum Q x u o → ac_compact Q e o u y z →
        (ac_partner Q e o x y t ↔ ac_recip Q e o z t)) ∧
      (Q e e → Equivalent Q (Links (ac_partner Q e o)) ∧
        Equivalent (po_flip Q o) (Links (ac_compact Q e o))) ∧
      (¬ Q e e → Equivalent Q (Links (ac_compact Q e o)) ∧
        Equivalent (po_flip Q o) (Links (ac_partner Q e o))) := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  exact ⟨e,o,ra_origin w,am_one_live w,rt_decide w,ac_marks w,
    ac_total w,(ac_hermitian w).1,(ac_hermitian w).2,
    fun xu g => ac_dual_iff w xu g,ac_links w⟩

#print axioms ac_shift
#print axioms ac_recip
#print axioms ac_compact
#print axioms ac_partner
#print axioms ac_recip_total
#print axioms ac_recip_zero
#print axioms ac_recip_unique
#print axioms ac_shift_total
#print axioms ac_shift_unique
#print axioms ac_shift_zero
#print axioms ac_compact_unique
#print axioms ac_partner_unique
#print axioms ac_total
#print axioms ac_contacts
#print axioms ac_level
#print axioms ac_compact_zero
#print axioms ac_partner_zero
#print axioms ac_unit
#print axioms ac_decode
#print axioms ac_links
#print axioms ac_star_product
#print axioms ac_star_shift
#print axioms ac_star_recip
#print axioms ac_swap
#print axioms ac_hermitian
#print axioms ac_duality
#print axioms ac_move
#print axioms ac_dual_iff
#print axioms ac_vanish
#print axioms ac_disjoint
#print axioms ac_marks
#print axioms ac_from_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

import ReturnOrderPower
import ReturnOrderFaithful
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

/-- Use an internal count as the exponent of the shifted reading. -/
def rgc_eval (Q : X → X → Prop) (e o a x y z : X) :=
  ∃ v u, ap_value Q e o x y v ∧ IntrinsicSum Q e v u ∧ rpow_at Q e o u a z

/-- The other face uses the same exponent and the existing convention
    for the reciprocal at zero. -/
def rgc_partner (Q : X → X → Prop) (e o a x y z : X) :=
  ∃ v b u d, ap_value Q e o x y v ∧ IntrinsicSum Q v b o ∧
    IntrinsicSum Q e b u ∧ rpow_at Q e o u a d ∧ ac_recip Q e o d z

theorem rgc_unique (w : rw_marked Q e o f M D P)
    (g : rgc_eval Q e o a x y z) (h : rgc_eval Q e o a x y t) : SameRow Q z t := by
  obtain ⟨_,_,p,s,r⟩ := g
  obtain ⟨_,_,q,l,k⟩ := h
  have m := (ag_rows w am_refl (ap_unique w p q) am_refl).mp s
  exact rpow_congr w r k ((an_group w).single m l) am_refl

theorem rgc_partner_unique (w : rw_marked Q e o f M D P)
    (g : rgc_partner Q e o a x y z) (h : rgc_partner Q e o a x y t) : SameRow Q z t := by
  obtain ⟨_,_,_,_,p,n,s,r,i⟩ := g
  obtain ⟨_,_,_,_,q,b,l,k,j⟩ := h
  have neg := an_unique w ((ag_rows w (ap_unique w p q) am_refl am_refl).mp n) b
  have m := (ag_rows w am_refl neg am_refl).mp s
  exact ac_recip_unique w i j (rpow_congr w r k ((an_group w).single m l) am_refl)

theorem rgc_total (w : rw_marked Q e o f M D P) (ha : rc_count Q e o a) (x y : X) :
    (∃ z, rgc_eval Q e o a x y z ∧ ∀ t, rgc_eval Q e o a x y t → SameRow Q t z) ∧
    (∃ z, rgc_partner Q e o a x y z ∧ ∀ t, rgc_partner Q e o a x y t → SameRow Q t z) := by
  obtain ⟨v,p,_⟩ := ap_total w x y
  obtain ⟨u,ru,ev,_⟩ := ah_sum w am_unit p.1
  obtain ⟨z,_,r,_⟩ := rpow_total w ru ha
  obtain ⟨b,vb,_⟩ := (an_group w).inverse v
  have rb := az_diff_axis w p.1 (am_null w) vb
  obtain ⟨c,rc,eb,_⟩ := ah_sum w am_unit rb
  obtain ⟨d,rd,k,_⟩ := rpow_total w rc ha
  obtain ⟨t,i⟩ := ac_recip_total w rd
  have g : rgc_eval Q e o a x y z := ⟨v,u,p,ev,r⟩
  have h : rgc_partner Q e o a x y t := ⟨v,b,c,d,p,vb,eb,k,i⟩
  exact ⟨⟨z,g,fun _ m => rgc_unique w m g⟩,⟨t,h,fun _ m => rgc_partner_unique w m h⟩⟩

theorem rgc_unit (w : rw_marked Q e o f M D P) (ha : rc_count Q e o a)
    (p : ap_value Q e o x y o) : rgc_eval Q e o a x y e ∧ rgc_partner Q e o a x y e := by
  have zero := (an_group w).reversible.zero (ra_origin w)
  exact ⟨⟨o,e,p,(zero e).2,rpow_unit w ha⟩,
    ⟨o,o,e,e,p,(zero o).1,(zero e).2,rpow_unit w ha,.inr am_one_left⟩⟩

/-- On a nonzero count, the only information needed to test
    vanishing of the shifted power is the input sum. -/
theorem rgc_level (w : rw_marked Q e o f M D P) (na : ¬ SameRow Q a o)
    (s : IntrinsicSum Q e v u) (p : rpow_at Q e o u a z) :
    SameRow Q z o ↔ IntrinsicSum Q e v o :=
  (rpow_vanish w p na).trans ⟨fun h => (ag_rows w am_refl am_refl h).mp s,
    fun h => (an_group w).single s h⟩

theorem rgc_zero (w : rw_marked Q e o f M D P) (na : ¬ SameRow Q a o)
    (g : rgc_eval Q e o a x y z) (k : ac_compact Q e o x y t) :
    SameRow Q z o ↔ SameRow Q t o := by
  obtain ⟨_,_,p,s,r⟩ := g
  obtain ⟨_,q,h⟩ := k
  exact (rgc_level w na s r).trans
    ((ag_rows w am_refl (ap_unique w p q) am_refl).trans (ac_shift_zero w h).symm)

theorem rgc_partner_zero (w : rw_marked Q e o f M D P) (na : ¬ SameRow Q a o)
    (g : rgc_partner Q e o a x y z) (k : ac_partner Q e o x y t) :
    SameRow Q z o ↔ SameRow Q t o := by
  obtain ⟨_,_,_,_,p,n,s,r,i⟩ := g
  obtain ⟨_,_,_,q,m,h,j⟩ := k
  have neg := an_unique w ((ag_rows w (ap_unique w p q) am_refl am_refl).mp n) m
  exact (ac_recip_zero w i).trans ((rgc_level w na s r).trans
    ((ag_rows w am_refl neg am_refl).trans ((ac_recip_zero w j).trans (ac_shift_zero w h)).symm))

/-- Both link relations agree with the original cubic pair for
    every positive count. -/
theorem rgc_links (w : rw_marked Q e o f M D P) (ha : rc_count Q e o a)
    (na : ¬ SameRow Q a o) :
    Equivalent (Links (rgc_eval Q e o a)) (Links (ac_compact Q e o)) ∧
    Equivalent (Links (rgc_partner Q e o a)) (Links (ac_partner Q e o)) := by
  have p := an_map w
  have sym : ∀ x y, po_flip Q o x y → po_flip Q o y x := by
    rintro x y ⟨t,yt,xt⟩
    obtain ⟨u,xu⟩ := p.1.1.1 x
    exact ⟨u,xu,w.1 _ _ ((p.1.2.2 xu (p.2 yt)).mp xt)⟩
  have blank : ∀ x, Origin (po_flip Q o) x → Origin Q x := by
    intro x ox y xy
    obtain ⟨t,yt⟩ := p.1.1.1 y
    exact ox t ⟨y,p.2 yt,xy⟩
  have ca := fun x y => (rgc_total w ha x y).1
  have pa := fun x y => (rgc_total w ha x y).2
  have cu {x y} (h : ap_value Q e o x y o) := (rgc_unit w ha h).1
  have pu {x y} (h : ap_value Q e o x y o) := (rgc_unit w ha h).2
  have cz {x y z} (h : rgc_eval Q e o a x y z) :
      (Q e e → (SameRow Q z o ↔ po_flip Q o x y)) ∧
      (¬ Q e e → (SameRow Q z o ↔ Q x y)) := by
    obtain ⟨_,k,_⟩ := (ac_total w x y).1
    have t := rgc_zero w na h k
    exact ⟨fun r => t.trans ((ac_compact_zero w k).1 r),fun r => t.trans ((ac_compact_zero w k).2 r)⟩
  have pz {x y z} (h : rgc_partner Q e o a x y z) :
      (Q e e → (SameRow Q z o ↔ Q x y)) ∧
      (¬ Q e e → (SameRow Q z o ↔ po_flip Q o x y)) := by
    obtain ⟨_,k,_⟩ := (ac_total w x y).2
    have t := rgc_partner_zero w na h k
    exact ⟨fun r => t.trans ((ac_partner_zero w k).1 r),fun r => t.trans ((ac_partner_zero w k).2 r)⟩
  rcases rt_decide w with on|off
  · have g := ac_decode w sym blank ca cu (fun k => (cz k).1 on)
    have h := ac_decode w w.1 (fun _ r => r) pa pu (fun k => (pz k).1 on)
    obtain ⟨b,c⟩ := (ac_links w).1 on
    exact ⟨fun x y => (g x y).symm.trans (c x y),fun x y => (h x y).symm.trans (b x y)⟩
  have g := ac_decode w w.1 (fun _ r => r) ca cu (fun k => (cz k).2 off)
  have h := ac_decode w sym blank pa pu (fun k => (pz k).2 off)
  obtain ⟨b,c⟩ := (ac_links w).2 off
  exact ⟨fun x y => (g x y).symm.trans (b x y),fun x y => (h x y).symm.trans (c x y)⟩

/-- The two successors after the unit give exactly the two
    multiplications used in the cubic shift. -/
theorem rgc_shift (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e b)
    (be : IntrinsicSum Q b e a) :
    (∃ u, IntrinsicSum Q e v u ∧ rpow_at Q e o u a z) ↔ ac_shift Q e o v z := by
  constructor
  · rintro ⟨u,s,p⟩
    obtain ⟨j,m,_⟩ := am_total w p.1 u
    exact ⟨u,j,s,m,(rpow_step w (rpow_succ (rpow_one w p.1) ee m) be).mp p⟩
  rintro ⟨u,j,s,m,n⟩
  exact ⟨u,s,rpow_succ (rpow_succ (rpow_one w (ad_axis w m)) ee m) be n⟩

theorem rgc_third (w : rw_marked Q e o f M D P)
    (ee : IntrinsicSum Q e e b) (be : IntrinsicSum Q b e a) :
    (rgc_eval Q e o a x y z ↔ ac_compact Q e o x y z) ∧
    (rgc_partner Q e o a x y z ↔ ac_partner Q e o x y z) := by
  constructor <;> constructor
  · rintro ⟨v,u,p,s,m⟩
    exact ⟨v,p,(rgc_shift w ee be).mp ⟨u,s,m⟩⟩
  · rintro ⟨v,p,h⟩
    obtain ⟨u,s,m⟩ := (rgc_shift w ee be).mpr h
    exact ⟨v,u,p,s,m⟩
  · rintro ⟨v,k,u,d,p,n,s,m,r⟩
    exact ⟨v,k,d,p,n,(rgc_shift w ee be).mp ⟨u,s,m⟩,r⟩
  rintro ⟨v,k,d,p,n,h,r⟩
  obtain ⟨u,s,m⟩ := (rgc_shift w ee be).mpr h
  exact ⟨v,k,u,d,p,n,s,m,r⟩

theorem rgc_mark (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e v) :
    rgc_eval Q e o a e e z ↔ rpow_at Q e o v a z := by
  refine ⟨?_,fun p => ⟨e,v,ap_scalar w am_unit,ee,p⟩⟩
  rintro ⟨u,k,p,s,m⟩
  have ek := (ag_rows w am_refl (ap_unique w p (ap_scalar w am_unit)) am_refl).mp s
  exact rpow_base w m ((an_group w).single ek ee)

/-- Agreement at the marked entry detects the exponent row.
    Positive exponents can agree on every link and still fail this test. -/
theorem rgc_faithful (w : rw_marked Q e o f M D P)
    (p : rgc_eval Q e o a e e y) (q : rgc_eval Q e o b e e z) :
    SameRow Q y z ↔ SameRow Q a b := by
  obtain ⟨_,ee⟩ := (an_group w).reversible.total e e
  exact rpow_faithful w ee ((rgc_mark w ee).mp p) ((rgc_mark w ee).mp q)

theorem rgc_cubic_iff (w : rw_marked Q e o f M D P) :
    (∀ x y z, rgc_eval Q e o a x y z ↔ ac_compact Q e o x y z) ↔
      ∃ b, IntrinsicSum Q e e b ∧ IntrinsicSum Q b e a := by
  constructor
  · intro h
    obtain ⟨b,ee⟩ := (an_group w).reversible.total e e
    obtain ⟨c,be⟩ := (an_group w).reversible.total b e
    obtain ⟨z,p,_⟩ := (ac_total w e e).1
    have ca := (rgc_faithful w ((rgc_third w ee be).1.mpr p) ((h e e z).mpr p)).mp am_refl
    exact ⟨b,ee,(ag_rows w am_refl am_refl ca).mp be⟩
  rintro ⟨b,ee,be⟩ x y z
  exact (rgc_third w ee be).1

theorem rgc_from_rows (h : Concise.ContactInput.rows Q) :
    ∃ e o f M D P, rw_marked Q e o f M D P ∧
      (∀ a, rc_count Q e o a → ¬ SameRow Q a o →
        (∀ x y, (∃ z, rgc_eval Q e o a x y z ∧ ∀ t, rgc_eval Q e o a x y t → SameRow Q t z) ∧
          (∃ z, rgc_partner Q e o a x y z ∧ ∀ t, rgc_partner Q e o a x y t → SameRow Q t z)) ∧
        Equivalent (Links (rgc_eval Q e o a)) (Links (ac_compact Q e o)) ∧
        Equivalent (Links (rgc_partner Q e o a)) (Links (ac_partner Q e o))) ∧
      (∀ a b y z, rgc_eval Q e o a e e y → rgc_eval Q e o b e e z →
        (SameRow Q y z ↔ SameRow Q a b)) ∧
      ∀ a, (∀ x y z, rgc_eval Q e o a x y z ↔ ac_compact Q e o x y z) ↔
        ∃ b, IntrinsicSum Q e e b ∧ IntrinsicSum Q b e a := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  exact ⟨e,o,f,M,D,P,w,fun _ ha na => ⟨rgc_total w ha,rgc_links w ha na⟩,
    fun _ _ _ _ => rgc_faithful w,fun _ => rgc_cubic_iff w⟩


/-- Exponent one preserves the two link relations yet gives a
    different value at the marked entry of the compact table. -/
theorem rgc_linear (w : rw_marked Q e o f M D P) :
    Equivalent (Links (rgc_eval Q e o e)) (Links (ac_compact Q e o)) ∧
    Equivalent (Links (rgc_partner Q e o e)) (Links (ac_partner Q e o)) ∧
    ∃ b, IntrinsicSum Q e e b ∧ rgc_eval Q e o e e e b ∧
      ∀ z, ac_compact Q e o e e z → ¬ SameRow Q b z := by
  obtain ⟨c,p⟩ := rgc_links w (rc_one w) (am_one_live w)
  obtain ⟨b,ee⟩ := (an_group w).reversible.total e e
  obtain ⟨d,be⟩ := (an_group w).reversible.total b e
  have k := (rgc_mark w ee).mpr (rpow_one w (an_sum_axis w am_unit am_unit ee))
  refine ⟨c,p,b,ee,k,?_⟩
  intro z g r
  exact ro_strict w (ro_trans w (roc_next w ee) (roc_next w be))
    ((rgc_faithful w k ((rgc_third w ee be).1.mpr g)).mp r)

#print axioms rgc_eval
#print axioms rgc_partner
#print axioms rgc_unique
#print axioms rgc_partner_unique
#print axioms rgc_total
#print axioms rgc_unit
#print axioms rgc_level
#print axioms rgc_zero
#print axioms rgc_partner_zero
#print axioms rgc_links
#print axioms rgc_shift
#print axioms rgc_third
#print axioms rgc_mark
#print axioms rgc_faithful
#print axioms rgc_cubic_iff
#print axioms rgc_from_rows
#print axioms rgc_linear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

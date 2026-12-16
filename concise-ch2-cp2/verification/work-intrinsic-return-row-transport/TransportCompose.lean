import TransportAffine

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

/-- Multiplication along a chart change, even at a pole of the second chart. -/
theorem ta_power (w : rw_marked Q e o f M D P)
    (yt : IntrinsicSum Q y t z) (xu : ta_chart Q e o y x u)
    (a₁ : rgc_eval Q e o i x y a) (b₁ : rgc_eval Q e o i u t b)
    (c₁ : rgc_eval Q e o i x z c) : am_mul Q e o a b c := by
  obtain ⟨d,q,xy,ed,qa⟩ := a₁
  obtain ⟨j,r,ut,ej,rb⟩ := b₁
  obtain ⟨k,s,xz,ek,sc⟩ := c₁
  have qr := ta_factor w yt xy ed ((ta_normal w xy ed).mp xu) ut ej xz ek
  exact (rpow_product w qr qa rb).mp sc

theorem ta_cubic (w : rw_marked Q e o f M D P)
    (yt : IntrinsicSum Q y t z) (xu : ta_chart Q e o y x u)
    (a₁ : ac_compact Q e o x y a) (b₁ : ac_compact Q e o u t b)
    (c₁ : ac_compact Q e o x z c) : am_mul Q e o a b c := by
  obtain ⟨p,ee⟩ := (an_group w).reversible.total e e
  obtain ⟨j,pe⟩ := (an_group w).reversible.total p e
  exact ta_power w yt xu ((rgc_third w ee pe).1.mpr a₁)
    ((rgc_third w ee pe).1.mpr b₁) ((rgc_third w ee pe).1.mpr c₁)

theorem ta_recip_axis (w : rw_marked Q e o f M D P) (r : ac_recip Q e o a p) :
    Aligned Q e p := by
  rcases r with ⟨_,h⟩|m
  · exact am_along (am_null w) (am_rev h)
  exact ad_axis w (am_reverse w m)

/-- Extending reciprocals by zero preserves products. -/
theorem ta_recip_mul (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b c) (ap : ac_recip Q e o a p)
    (bq : ac_recip Q e o b q) (cr : ac_recip Q e o c r) : am_mul Q e o p q r := by
  have rp := ta_recip_axis w ap
  rcases ap with ⟨ao,po⟩|ae
  · exact .inl ⟨po,(ac_recip_zero w cr).mpr ((am_zero w ab).mpr (.inl ao))⟩
  rcases bq with ⟨bo,qo⟩|be
  · have ro := (ac_recip_zero w cr).mpr ((am_zero w ab).mpr (.inr bo))
    exact am_move w (am_zero_right w rp) am_refl (am_rev qo) (am_rev ro)
  obtain ⟨i,pq,_⟩ := am_total w rp q
  have bi := raq_cross w pq be (am_one_right w rp)
  have ci : ac_recip Q e o c i := .inr (am_compose w ab bi ae)
  exact am_move w pq am_refl am_refl (ac_recip_unique w ci cr am_refl)

theorem ta_partner (w : rw_marked Q e o f M D P)
    (yt : IntrinsicSum Q y t z) (xn : IntrinsicSum Q x n o)
    (nu : ta_chart Q e o y n u) (vu : IntrinsicSum Q v u o)
    (a₁ : ac_partner Q e o x y a) (b₁ : ac_partner Q e o v t b)
    (c₁ : ac_partner Q e o x z c) : am_mul Q e o a b c := by
  obtain ⟨_,a₂,_⟩ := (ac_total w n y).1
  obtain ⟨_,b₂,_⟩ := (ac_total w u t).1
  obtain ⟨_,c₂,_⟩ := (ac_total w n z).1
  exact ta_recip_mul w (ta_cubic w yt nu a₂ b₂ c₂)
    (ac_duality w xn a₂ a₁) (ac_duality w vu b₂ b₁) (ac_duality w xn c₂ c₁)

/-- Nonvanishing is exactly the domain of the affine chart. Only the
    intermediate point is required to be finite for multiplication. -/
def ta_cocycle (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) :=
  (∀ x y, ∃ a, K x y a ∧ ∀ b, K x y b → SameRow Q b a) ∧
  (∀ x y a, K x y a → ((∃ u, ta_chart Q e o y x u) ↔ ¬ SameRow Q a o)) ∧
  ∀ y t z x u a b c, IntrinsicSum Q y t z → ta_chart Q e o y x u →
    K x y a → K u t b → K x z c → am_mul Q e o a b c

/-- Compare both faces on the same chart by negating the first label. -/
def ta_reverse (Q : X → X → Prop) (o : X) (L : X → X → X → Prop) (x y a : X) :=
  ∃ n, IntrinsicSum Q n x o ∧ L n y a

theorem ta_reversed (w : rw_marked Q e o f M D P)
    (h : ta_reverse Q o (rgc_partner Q e o i) x y a) :
    ∃ b, rgc_eval Q e o i x y b ∧ ac_recip Q e o b a := by
  obtain ⟨n,nx,r,s,q,b,p,rs,es,k,h⟩ := h
  obtain ⟨v,xv,_⟩ := ap_total w x y
  obtain ⟨t,rv⟩ := (an_group w).reversible.total r v
  have to' := ap_unique w (ap_add w p xv nx rv) (ap_zero w y)
  have vs := an_unique w ((ag_rows w am_refl am_refl to').mp rv) rs
  exact ⟨b,⟨s,q,ap_compat w xv am_refl am_refl vs,es,k⟩,h⟩

theorem ta_power_domain (w : rw_marked Q e o f M D P) (ni : ¬ SameRow Q i o)
    (h : rgc_eval Q e o i x y a) : (∃ u, ta_chart Q e o y x u) ↔ ¬ SameRow Q a o := by
  obtain ⟨_,_,p,s,k⟩ := h
  exact (ta_domain w p).trans
    ⟨fun n v => n ((rgc_level w ni s k).mp v),fun n v => n ((rgc_level w ni s k).mpr v)⟩

/-- All positive powers satisfy the full composition law. -/
theorem ta_power_iff (w : rw_marked Q e o f M D P) :
    ta_cocycle Q e o (rgc_eval Q e o i) ↔ rc_count Q e o i ∧ ¬ SameRow Q i o := by
  constructor
  · intro h
    obtain ⟨_,⟨_,_,_,_,k⟩,_⟩ := h.1 e e
    refine ⟨rpow_count k,?_⟩
    intro io'
    obtain ⟨n,en,_⟩ := (an_group w).inverse e
    have p := ap_scalar w (an_axis w en).1
    have g : rgc_eval Q e o i n e e := ⟨n,o,p,en,rpow_null (am_null w) io' am_refl⟩
    obtain ⟨_,j⟩ := (h.2.1 n e e g).mpr (am_one_live w)
    exact ta_no_pole w p en j
  rintro ⟨hi,ni⟩
  exact ⟨fun x y => (rgc_total w hi x y).1,fun _ _ _ => ta_power_domain w ni,
    fun _ _ _ _ _ _ _ _ => ta_power w⟩

theorem ta_reverse_iff (w : rw_marked Q e o f M D P) :
    ta_cocycle Q e o (ta_reverse Q o (rgc_partner Q e o i)) ↔
      rc_count Q e o i ∧ ¬ SameRow Q i o := by
  constructor
  · intro h
    obtain ⟨_,v,_⟩ := h.1 e e
    obtain ⟨_,⟨_,_,_,_,k⟩,_⟩ := ta_reversed w v
    refine ⟨rpow_count k,?_⟩
    intro io'
    obtain ⟨n,en,_⟩ := (an_group w).inverse e
    have g : rgc_partner Q e o i e e e :=
      ⟨e,n,o,e,ap_scalar w am_unit,en,en,rpow_null (am_null w) io' am_refl,.inr am_one_left⟩
    obtain ⟨_,j⟩ := (h.2.1 n e e ⟨e,en,g⟩).mpr (am_one_live w)
    exact ta_no_pole w (ap_scalar w (an_axis w en).1) en j
  rintro ⟨hi,ni⟩
  refine ⟨?_,?_,?_⟩
  · intro x y
    obtain ⟨n,_,nx⟩ := (an_group w).inverse x
    obtain ⟨a,ny,_⟩ := (rgc_total w hi n y).2
    have g : ta_reverse Q o (rgc_partner Q e o i) x y a := ⟨n,nx,ny⟩
    refine ⟨a,g,?_⟩
    intro b h
    obtain ⟨_,q,u⟩ := ta_reversed w h
    obtain ⟨_,p,v⟩ := ta_reversed w g
    exact ac_recip_unique w u v (rgc_unique w q p)
  · intro x y a h
    obtain ⟨_,p,v⟩ := ta_reversed w h
    have j := ac_recip_zero w v
    exact (ta_power_domain w ni p).trans ⟨fun n r => n (j.mp r),fun n r => n (j.mpr r)⟩
  intro y t z x u a b c yt xu h j k
  obtain ⟨_,p,f₁⟩ := ta_reversed w h
  obtain ⟨_,q,f₂⟩ := ta_reversed w j
  obtain ⟨_,r,f₃⟩ := ta_reversed w k
  exact ta_recip_mul w (ta_power w yt xu p q r) f₁ f₂ f₃

theorem ta_transfer (p : ∀ x y z, K x y z ↔ L x y z)
    (h : ta_cocycle Q e o K) : ta_cocycle Q e o L := by
  refine ⟨?_,fun x y a t => h.2.1 _ _ _ ((p x y a).mpr t),?_⟩
  · intro x y
    obtain ⟨a,ha,j⟩ := h.1 x y
    exact ⟨a,(p _ _ _).mp ha,fun b hb => j b ((p _ _ _).mpr hb)⟩
  intro y t z x u a b c yt xu l m n
  exact h.2.2 y t z x u a b c yt xu ((p _ _ _).mpr l) ((p _ _ _).mpr m) ((p _ _ _).mpr n)

theorem ta_both (w : rw_marked Q e o f M D P) :
    ta_cocycle Q e o (ac_compact Q e o) ∧
    ta_cocycle Q e o (ta_reverse Q o (ac_partner Q e o)) := by
  obtain ⟨p,ee⟩ := (an_group w).reversible.total e e
  obtain ⟨i,pe⟩ := (an_group w).reversible.total p e
  have cp := rc_succ (rc_one w) ee
  have hi : rc_count Q e o i ∧ ¬ SameRow Q i o := ⟨rc_succ cp pe,roc_live w cp pe⟩
  refine ⟨ta_transfer (fun _ _ _ => (rgc_third w ee pe).1) ((ta_power_iff w).mpr hi),
    ta_transfer ?_ ((ta_reverse_iff w).mpr hi)⟩
  intro x y a
  exact ⟨fun ⟨n,h,p⟩ => ⟨n,h,(rgc_third w ee pe).2.mp p⟩,
    fun ⟨n,h,p⟩ => ⟨n,h,(rgc_third w ee pe).2.mpr p⟩⟩

/-- Exact chart support and composition force the identity value
    without requiring unit normalization as a separate premise. -/
theorem ta_unit (w : rw_marked Q e o f M D P)
    (p : ta_cocycle Q e o K) (h : K x o a) : SameRow Q a e := by
  have zero := (an_group w).reversible.zero (ra_origin w) o
  have xx : ta_chart Q e o o x x := (ta_zero w).mpr am_refl
  have na := (p.2.1 x o a h).mp ⟨x,xx⟩
  have aa := p.2.2 o o o x x a a a zero.1 xx h h h
  exact (am_cancel w na aa (am_one_right w (ad_axis w aa))).mpr am_refl

/-- The factor at the reversed chart is a genuine multiplicative inverse
    at every point of the forward domain. -/
theorem ta_back (w : rw_marked Q e o f M D P)
    (p : ta_cocycle Q e o K) (yt : IntrinsicSum Q y t o)
    (xu : ta_chart Q e o y x u) (h : K x y a) (j : K u t b) :
    am_mul Q e o a b e ∧ am_mul Q e o b a e := by
  obtain ⟨c,k,_⟩ := p.1 x o
  have m := am_move w (p.2.2 _ _ _ _ _ _ _ _ yt xu h j k) am_refl am_refl (ta_unit w p k)
  exact ⟨m,am_reverse w m⟩

/-- On the same relation with the same marks, yet allowing independent
    counting exponents, chart composition and exact support leave every
    positive exponent possible. The linear pair also reproduces its
    contacts and values but fails the specified stationary observation. -/
theorem ta_from_rows (h : Concise.ContactInput.rows Q) :
    ∃ e o f M D P, rw_marked Q e o f M D P ∧
      ta_cocycle Q e o (ac_compact Q e o) ∧
      ta_cocycle Q e o (ta_reverse Q o (ac_partner Q e o)) ∧
      (∀ i j, (ta_cocycle Q e o (rgc_eval Q e o i) ∧
        ta_cocycle Q e o (ta_reverse Q o (rgc_partner Q e o j))) ↔
          (rc_count Q e o i ∧ ¬ SameRow Q i o) ∧ (rc_count Q e o j ∧ ¬ SameRow Q j o)) ∧
      ta_cocycle Q e o (rgc_eval Q e o e) ∧
      ta_cocycle Q e o (ta_reverse Q o (rgc_partner Q e o e)) ∧
      Equivalent (Links (rgc_eval Q e o e)) (Links (ac_compact Q e o)) ∧
      Equivalent (Links (rgc_partner Q e o e)) (Links (ac_partner Q e o)) ∧
      (∃ N, ((Q e e ∧ N = Links (rgc_partner Q e o e)) ∨
          (¬ Q e e ∧ N = Links (rgc_eval Q e o e))) ∧
        Equivalent Q N ∧ rw_marked N e o f M D P ∧
        ∀ x y z, (rgc_eval Q e o e x y z ↔ rgc_eval N e o e x y z) ∧
          (rgc_partner Q e o e x y z ↔ rgc_partner N e o e x y z)) ∧
      ¬ rax_observe Q e (rgc_eval Q e o e) (rgc_partner Q e o e) := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  have one : rc_count Q e o e ∧ ¬ SameRow Q e o := ⟨rc_one w,am_one_live w⟩
  refine ⟨e,o,f,M,D,P,w,(ta_both w).1,(ta_both w).2,?_,
    (ta_power_iff w).mpr one,(ta_reverse_iff w).mpr one,rax_counter w⟩
  exact fun i j => ⟨fun p => ⟨(ta_power_iff w).mp p.1,(ta_reverse_iff w).mp p.2⟩,
    fun p => ⟨(ta_power_iff w).mpr p.1,(ta_reverse_iff w).mpr p.2⟩⟩


#print axioms ta_power
#print axioms ta_cubic
#print axioms ta_recip_axis
#print axioms ta_recip_mul
#print axioms ta_partner
#print axioms ta_cocycle
#print axioms ta_reverse
#print axioms ta_reversed
#print axioms ta_power_domain
#print axioms ta_power_iff
#print axioms ta_reverse_iff
#print axioms ta_transfer
#print axioms ta_both
#print axioms ta_unit
#print axioms ta_back
#print axioms ta_from_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

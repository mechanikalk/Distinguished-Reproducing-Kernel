import ReturnOrderBase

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

/-- The grid reaches each nonzero axial row by two steps of one
    motion. Its intermediate point is a square root in the row arithmetic. -/
theorem rr_root (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) :
    ∃ b, Aligned Q e b ∧ am_mul Q e o b b a := by
  rcases w.2.2.2.2.2.2.2.2 a ra with ao|⟨H,J,b,_,_,p,eb,ba,_⟩
  · exact ⟨o,am_null w,.inl ⟨am_refl,ao⟩⟩
  exact ⟨b,p.1.aligned eb,am_of (am_exact w p) eb ba⟩

/-- Multiplying the squares or squaring the product gives the same row.
    The final multiplication may use the original output representative. -/
theorem rr_square_product (w : rw_marked Q e o f M D P)
    (tt : am_mul Q e o t t a) (uu : am_mul Q e o u u b)
    (tu : am_mul Q e o t u d) (ab : am_mul Q e o a b c) :
    am_mul Q e o d d c := by
  have rt := ad_axis w tt
  obtain ⟨x,tb,_⟩ := am_total w rt b
  obtain ⟨y,tx,_⟩ := am_total w rt x
  have ud := az_exchange w tu (ah_reverse w (ad_axis w uu) tu) uu tu tb
  have cy := am_assoc w tt tb ab tx
  exact am_compose w tu ud (am_move w tx am_refl am_refl (am_rev cy))

theorem rr_square_star (w : rw_marked Q e o f M D P)
    (tt : am_mul Q e o t t a) (tu : am_star Q e o t u) (ab : am_star Q e o a b) :
    am_mul Q e o u u b := by
  obtain ⟨x,uu,_⟩ := am_total w (am_star_axis w (am_star_rev w tu)) u
  exact am_move w uu am_refl am_refl (am_star_congr w (am_anti w tu tu tt uu) ab am_refl)

/-- If t² = a, the product of t and its adjoint is fixed and squares
    to the product of a and its adjoint. -/
theorem rr_norm (w : rw_marked Q e o f M D P)
    (ab : am_star Q e o a b) (m : am_mul Q e o a b c) : ro_real_square Q e o c := by
  obtain ⟨t,rt,tt⟩ := rr_root w (am_star_axis w ab)
  obtain ⟨u,_,tu,ut,_⟩ := am_star_total w rt
  obtain ⟨d,p,_⟩ := am_total w rt u
  exact ⟨d,am_anti w tu ut p p,rr_square_product w tt (rr_square_star w tt tu ab) p m⟩

/-- Two roots of the same square are opposite or have identical rows.
    When the sum is nonzero, multiplication by it cancels. -/
theorem rr_square_split (w : rw_marked Q e o f M D P)
    (tt : am_mul Q e o t t a) (uu : am_mul Q e o u u a) :
    SameRow Q t u ∨ IntrinsicSum Q t u o := by
  have rt := ad_axis w tt
  have ru := ad_axis w uu
  have g := an_group w
  obtain ⟨x,s⟩ := g.reversible.total t u
  rcases ag_classify w x with h|⟨k,h⟩
  · exact .inr ((ag_rows w am_refl am_refl ((am_is_zero w).mp h)).mp s)
  have rx := an_sum_axis w rt ru s
  obtain ⟨b,tu,_⟩ := am_total w rt u
  obtain ⟨c,xt,_⟩ := am_total w rx t
  obtain ⟨d,xu,_⟩ := am_total w rx u
  have ac := ad_right w g s tt (ah_reverse w ru tu) xt
  have bd := ad_right w g s tu uu xu
  exact .inl ((am_cancel w (fun r => g.origin k ((r k).mp h)) xt xu).mpr (g.comm ac bd))

/-- The adjoint of a root of a fixed scalar is either the same root
    or its negative. Its norm is therefore the scalar or its negative. -/
theorem rr_sign (w : rw_marked Q e o f M D P) (sa : am_star Q e o a a) :
    ro_real_square Q e o a ∨ ∃ d, ro_real_square Q e o d ∧ IntrinsicSum Q a d o := by
  obtain ⟨t,rt,tt⟩ := rr_root w (am_star_axis w sa)
  obtain ⟨u,_,tu,_⟩ := am_star_total w rt
  rcases rr_square_split w tt (rr_square_star w tt tu sa) with row|neg
  · exact .inl ⟨t,am_star_move w tu am_refl (am_rev row),tt⟩
  obtain ⟨d,m,_⟩ := am_total w rt u
  exact .inr ⟨d,rr_norm w tu m,ag_distrib w neg tt m (am_zero_right w rt)⟩

#print axioms rr_root
#print axioms rr_square_product
#print axioms rr_square_star
#print axioms rr_norm
#print axioms rr_square_split
#print axioms rr_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

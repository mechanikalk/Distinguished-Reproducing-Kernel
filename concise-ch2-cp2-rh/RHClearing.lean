import RHImmediate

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

variable {A B C E H : X → X → Prop} {S T : X → Prop}

/-- Compare contacts by applying the same motion to a mark and a probe. -/
def Matches (Q : X → X → Prop) (e x y a : X) : Prop :=
  ∀ A B, pmv_pair Q A B → ∀ t b, A e t → A y b → (Q x b ↔ Q a t)

/-- Test a single point x at a reachable mark s. Every joint reading of
    x and e giving s at e must have both its probe values reachable. -/
def Clears (Q : X → X → Prop) (e f : X) (S : X → Prop) (x s : X) : Prop :=
  S s ∧ ∀ A B, pmv_pair Q A B → ∀ v, A e s → A x v →
    ∃ a b, S a ∧ S b ∧ Matches Q e v e a ∧ Matches Q e v f b

theorem matches_value (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) :
    Matches Q e x y a ↔ ap_value Q e o x y a := by
  constructor
  · intro m
    refine ⟨ra,?_⟩
    rintro t b (⟨to',bo⟩|⟨A,B,p,et,yb⟩)
    · constructor
      · intro xb
        exact (ra_origin w x ((bo x).mp (w.1 x b xb))).elim
      intro at'
      exact (ra_origin w a ((to' a).mp (w.1 a t at'))).elim
    exact m A B p t b et yb
  intro h A B p t b et yb
  exact h.2 (.inr ⟨A,B,p,et,yb⟩)

/-- Every multiple of a certified denominator passes all joint readings,
    even when the point off the scalar axis has several names. -/
theorem multiple_clears (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (eq : ∀ z, S z ↔ Gaussian Q e o i z) (node : Node Q e o f i x p q)
    (hu : Gaussian Q e o i u) (qu : am_mul Q e o q u s) :
    Clears Q e f S x s := by
  obtain ⟨hq,_,_,qx,a,b,pa,pb,ha,hb,_⟩ := node
  refine ⟨(eq s).mpr (gaussian_mul w hi hq hu qu),?_⟩
  intro A B pair v es xv
  have ru := gaussian_axis w hu
  obtain ⟨r,up,_⟩ := am_total w ru p
  have sx := am_compose w (aq_comm w qu ru) qx up
  have rv := am_congr w sx (am_of (am_exact w pair) es xv) am_refl am_refl
  obtain ⟨c,ua,_⟩ := am_total w ru a
  obtain ⟨d,ub,_⟩ := am_total w ru b
  have hc := gaussian_mul w hi hu ha ua
  have hd := gaussian_mul w hi hu hb ub
  exact ⟨c,d,(eq c).mpr hc,(eq d).mpr hd,
    (matches_value w (gaussian_axis w hc)).mpr (ap_compat w (ap_linear w pa up ua) rv am_refl am_refl),
    (matches_value w (gaussian_axis w hd)).mpr (ap_compat w (ap_linear w pb up ub) rv am_refl am_refl)⟩

/-- The two contact tests recover the entire set of denominators. No
    primitivity or nonzero condition is imposed on the mark being tested. -/
theorem clears_iff (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (eq : ∀ z, S z ↔ Gaussian Q e o i z) (node : Node Q e o f i x p q) :
    Clears Q e f S x s ↔ ∃ u, Gaussian Q e o i u ∧ am_mul Q e o q u s := by
  constructor
  · rintro ⟨ss,test⟩
    have hs := (eq s).mp ss
    rcases ra_axis w (gaussian_axis w hs) with so|⟨A,B,pair,es⟩
    · exact ⟨o,gaussian_real w hi (.inl (rc_null am_refl)),
        am_move w (am_zero_right w (gaussian_axis w node.1)) am_refl am_refl (am_rev so)⟩
    obtain ⟨v,xv⟩ := pair.1.1 x
    obtain ⟨a,b,sa,sb,ma,mb⟩ := test A B (pmv_of pair) v es xv
    have ha := (eq a).mp sa
    have hb := (eq b).mp sb
    exact clearing_divides w hi node hs (am_of pair es xv)
      ((matches_value w (gaussian_axis w ha)).mp ma)
      ((matches_value w (gaussian_axis w hb)).mp mb) ha hb
  rintro ⟨u,hu,qu⟩
  exact multiple_clears w hi eq node hu qu

theorem clears_image (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ z, S z ↔ Gaussian Q e o i z)
    (node : Node Q e o f i x p q) (pair : pmv_pair Q A B) (ea : A e q) (s : X) :
    Clears Q e f S x s ↔ Moved S A s :=
  (clears_iff w hi eq node).trans (image_entry w pin eq pair ea).symm

/-- The left side asks about the point alone in the marked geometry. -/
theorem point_prime (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ z, S z ↔ Gaussian Q e o i z)
    (node : Node Q e o f i x p q) :
    ImmediateImage Q S (Clears Q e f S x) ↔ PrimeEquation Q e o i q := by
  obtain ⟨A,B,p,ea⟩ := (ra_axis w (gaussian_axis w node.1)).resolve_left node.2.1
  exact image_prime w pin hi eq (pmv_of p) ea (clears_image w pin hi eq node (pmv_of p) ea)

#print axioms matches_value
#print axioms multiple_clears
#print axioms clears_iff
#print axioms clears_image
#print axioms point_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

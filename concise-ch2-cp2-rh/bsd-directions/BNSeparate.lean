import BNClosed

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
variable {K L : X → X → X → Prop}
variable {g h A B E F G H J N R S T U V W Y Z : X}
variable {J₀ : X → Prop}

/-- If two new readings can both be supplied by the same factor,
    their product was already present before admitting that factor. -/
theorem bn_single (w : rw_marked Q e o f M D P) (law : BNLaw Q e o J₀)
    (hg : ZRational Q e o g) (ng : ¬ SameRow Q g o)
    (hr : ZRational Q e o r) (nr : ¬ SameRow Q r o)
    (rs : am_mul Q e o r s t) (left : ¬ J₀ r) (right : ¬ J₀ s)
    (jr : BNLift Q e o J₀ g r) (js : BNLift Q e o J₀ g s) : J₀ t := by
  obtain ⟨a,gr,ja⟩ := jr.resolve_left left
  obtain ⟨b,gs,jb⟩ := js.resolve_left right
  obtain ⟨c,gg,_⟩ := am_total w (zr_axis w hg) g
  have hc := zr_mul w hg hg gg
  obtain ⟨v,ct,_⟩ := am_total w (zr_axis w hc) t
  have ab := aq_quad w gg rs gr gs ct
  have jv := (law.2 _ _ _ (zr_mul w hg hr gr) (aq_live w gr ng nr) ja ab).mp jb
  exact (law.2 _ _ _ hc (aq_live w gg ng ng) (law.1 _ ⟨g,hg,gg⟩) ct).mpr jv

/-- The question mentions only points, lines and generation.
    Even with the anchor supplied, no one seed generates both points. -/
def BNSeparate (Q : X → X → Prop) (e o d c W x U y V : X) : Prop :=
  BJPoint Q e o c W o ∧ BJPoint Q e o c x U ∧ BJPoint Q e o c y V ∧
  ∀ a b, BJPoint Q e o c a b → ∃ S, BHClosed Q e o d c S ∧
    S W o ∧ S a b ∧ ¬ (S x U ∧ S y V)

theorem bn_separate (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (Wd : IntrinsicSum Q W d o) (anchor : BJPoint Q e o c W o)
    (nW : ¬ SameRow Q W o) (pt : BJPoint Q e o c x U) (other : BJPoint Q e o c y V)
    (xr : IntrinsicSum Q x d r) (ys : IntrinsicSum Q y d s)
    (nr : ¬ SameRow Q r o) (rs : am_mul Q e o r s t)
    (law : BNLaw Q e o J₀) (yes : J₀ q) (left : ¬ J₀ r) (right : ¬ J₀ s) (both : ¬ J₀ t) :
    BNSeparate Q e o d c W x U y V := by
  refine ⟨anchor,pt,other,?_⟩
  intro a b seed
  have grp := an_group w
  have rd := zr_neg w anchor.1 Wd
  obtain ⟨p,ap⟩ := grp.reversible.toProbeSum.total a d
  have rp := zr_add w seed.1 rd ap
  have blank := law.1 o ⟨o,zr_whole w (.inl (rc_null am_refl)),am_zero_left⟩
  have choose : ∃ g, ZRational Q e o g ∧ ¬ SameRow Q g o ∧ BNLift Q e o J₀ g p := by
    rcases ro_cases w p with eq|np
    · exact ⟨e,zr_whole w (.inl (count_one w)),am_one_live w,
        .inl ((bn_same w law eq).mpr blank)⟩
    obtain ⟨h,pp,_⟩ := am_total w (zr_axis w rp) p
    exact ⟨p,rp,np,.inr ⟨h,pp,law.1 _ ⟨p,rp,pp⟩⟩⟩
  obtain ⟨g,hg,ng,hit⟩ := choose
  have span := bn_lift w law hg ng
  have closed := bn_closed w two en Wd anchor nW span (.inl yes)
  refine ⟨_,closed,fun _ add => (bn_same w span (grp.single Wd add)).mp (.inl blank),
    fun _ add => (bn_same w span (grp.single ap add)).mp hit,?_⟩
  rintro ⟨first,second⟩
  exact both (bn_single w law hg ng (zr_add w pt.1 rd xr) nr rs left right
    (first r xr) (second s ys))

#print axioms bn_single
#print axioms BNSeparate
#print axioms bn_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

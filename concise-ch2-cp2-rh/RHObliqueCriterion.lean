import RHObliqueBound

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

theorem oblique_skew_total (w : rw_marked Q e o f M D P)
    (ab : hs_form Q e o sign A B a) (na : ¬ SameRow Q a o)
    (ba : hs_form Q e o sign B A b) (nb : ¬ SameRow Q b o) :
    let D := ObliqueSkew Q e o sign A B
    ∃ z, CarrierTrace Q e o f (Chain D D) z := by
  have all : hs_defined Q e (ObliqueSkew Q e o sign A B) := by
    intro U ru
    obtain ⟨C,g⟩ := oblique_total w ab na ru
    obtain ⟨E,h⟩ := oblique_total w ba nb ru
    obtain ⟨x,u⟩ := (an_group w).reversible.onto E.1 C.1
    obtain ⟨y,v⟩ := (an_group w).reversible.onto E.2 C.2
    exact ⟨(x,y),C,E,g,h,u,v⟩
  have axis {U V} (h : ObliqueSkew Q e o sign A B U V) : Aligned Q e V.1 := by
    obtain ⟨_,_,p,q,s,_⟩ := h
    exact az_diff_axis w (oblique_out w q) (oblique_out w p) s
  apply carrier_trace_total w
  · intro U ru
    obtain ⟨V,h⟩ := all U ru
    obtain ⟨W,g⟩ := all V (axis h)
    exact ⟨W,V,h,g⟩
  rintro _ _ ⟨_,_,h⟩
  exact axis h

/-- The inverse overlap is one plus a real square on the compact face. -/
theorem oblique_excess (w : rw_marked Q e o f M D P)
    (read : hs_read Q e o true a x b y q t) (rt : am_mul Q e o r t e) :
    ∃ g, IntrinsicSum Q e g r ∧ ro_real_square Q e o g ∧ (SameRow Q g o ↔ SameRow Q q o) := by
  have source := read
  obtain ⟨i,_,_,_,_,_,xx,_,_,_,ij,_,live,_,qt⟩ := source
  have ni := fun h => live ((am_zero w ij).mpr (.inl h))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,pp,ll,_,tp,lq,_⟩ := hs_projection w read xx
  have real := fun {a b : X} (g : hs_div Q e o a i b) =>
    (hs_div_exact w (hs_axis w xx) ni).mp g
  have ts := ro_quot w (compact_square w xx) (compact_square w pp) ni (real tp)
  have qs := ro_quot w (compact_square w xx) (compact_square w ll) ni (real lq)
  have nt := fun h => am_one_live w ((am_zero w rt).mpr (.inr h))
  have rs := ro_quot w ts (ro_unit w).1 nt rt
  have nr := fun h => am_one_live w ((am_zero w rt).mpr (.inl h))
  obtain ⟨g,rq,_⟩ := am_total w (ad_axis w rt) q
  exact ⟨g,ag_distrib w (an_swap w qt) rt rq (am_one_right w (ad_axis w rt)),
    ro_product w rs qs rq,fun z => ((am_zero w rq).mp z).resolve_left nr,
    fun z => (am_zero w rq).mpr (.inr z)⟩

theorem oblique_skew_zero (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (read : hs_read Q e o true A.1 A.2 B.1 B.2 q t) (live : ¬ hs_form Q e o true A B o)
    (rt : am_mul Q e o r t e)
    (tr : CarrierTrace Q e o f (Chain (ObliqueSkew Q e o true A B) (ObliqueSkew Q e o true A B)) z) :
    (z = o ↔ r = e) ∧ (r = e ↔ q = o) := by
  obtain ⟨c,d,rc,ed,cz⟩ := oblique_skew_square w pin read live rt tr
  obtain ⟨g,eg,_,eq⟩ := oblique_excess w read rt
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have rq : r = e ↔ q = o := by
    constructor
    · intro he
      cases he
      have z := (an_group w).cancel eg (zero e).2 am_refl
      exact pin (rw_exact pin (am_null w)) (eq.mp z)
    intro h
    cases h
    exact pin (rw_exact pin am_unit) (am_rev ((rc_add_zero w (eq.mpr am_refl)).mp eg))
  refine ⟨⟨?_,?_⟩,rq⟩
  · intro h
    cases h
    exact pin (rw_exact pin am_unit) (ri_half_unique w rc ed ((rc_add_zero w am_refl).mp cz))
  intro h
  cases h
  exact pin (rw_exact pin (am_null w)) ((an_group w).cancel cz (zero c).2 ((an_group w).single ed rc))

/-- The single input B suffices to test contractivity on the entire carrier. -/
theorem oblique_criterion (w : rw_marked Q e o f M D P)
    (ab : hs_form Q e o true A B a) (na : ¬ SameRow Q a o) :
    let R := Oblique Q e o true A B
    (Contractive Q e o R ↔ FormAdjoint Q e o true R R) ∧
    (Contractive Q e o R ↔ ∃ V b c g, R B V ∧ hs_form Q e o true B B b ∧
      hs_form Q e o true V V c ∧ IntrinsicSum Q c g b ∧ ro_real_square Q e o g) := by
  have rb := (hs_args w ab).2
  obtain ⟨V,act⟩ := oblique_total (U:=B) w ab na rb
  obtain ⟨b,bb⟩ := hs_total w true rb rb B.2 B.2
  have rv := oblique_out w act
  obtain ⟨c,vv⟩ := hs_total w true rv rv V.2 V.2
  have adj := oblique_self w ab na
  refine ⟨⟨fun h => adj.mpr (oblique_one_test w act bb vv (h B V b c act bb vv)),
    oblique_contractive w⟩,?_,?_⟩
  · intro h
    obtain ⟨g,cg,sg⟩ := h B V b c act bb vv
    exact ⟨V,b,c,g,act,bb,vv,cg,sg⟩
  rintro ⟨_,_,_,_,h,i,j,k,l⟩
  exact oblique_contractive w (adj.mpr (oblique_one_test w h i j ⟨_,k,l⟩))

#print axioms oblique_skew_total
#print axioms oblique_excess
#print axioms oblique_skew_zero
#print axioms oblique_criterion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

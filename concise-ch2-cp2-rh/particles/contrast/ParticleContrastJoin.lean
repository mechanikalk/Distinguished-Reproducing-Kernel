import ParticleContrastOrder

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Multiplication of the two spreads leaves the first quadrance
    plus the second quadrance scaled by the first spread. -/
theorem particle_join_quadrance (w : rw_marked Q e o f M D₀ P)
    (first : hs_read Q e o true e x e o q s)
    (second : hs_read Q e o true e y e o p t)
    (joined : hs_read Q e o true e z e o l u)
    (st : am_mul Q e o s t u) (sp : am_mul Q e o s p b) :
    IntrinsicSum Q q b l := by
  have qs := (particle_order_coordinates w first).2.2
  have pt := (particle_order_coordinates w second).2.2
  have lu := (particle_order_coordinates w joined).2.2
  have ub := ag_distrib w (an_swap w pt) st sp (am_one_right w (ad_axis w st))
  exact az_difference w (an_swap w qs) (an_swap w lu) ub

/-- Two actual columns admit a third column with the product spread.
    The thermal composition supplies the point as well as the scalar. -/
theorem particle_contrast_join (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (first : hs_read Q e o true e x e o q s)
    (second : hs_read Q e o true e y e o p t) :
    ∃ z l u, hs_read Q e o true e z e o l u ∧ am_mul Q e o s t u ∧
      ∀ b, am_mul Q e o s p b → IntrinsicSum Q q b l := by
  obtain ⟨_,xx,_⟩ := (ac_total w x x).1
  obtain ⟨_,yy,_⟩ := (ac_total w y y).1
  obtain ⟨_,_,_,_,rx,_⟩ := thermal_probe w kc lp ((kc _ _ _).mpr xx)
  obtain ⟨_,_,_,_,ry,_⟩ := thermal_probe w kc lp ((kc _ _ _).mpr yy)
  obtain ⟨z,_,u,_,_,_,rz,_,mul,_⟩ := thermal_join w kc lp rx ry
  obtain ⟨_,rdx⟩ := rx.2.1
  obtain ⟨_,rdy⟩ := ry.2.1
  obtain ⟨l,rdz⟩ := rz.2.1
  have st := am_move w mul (hs_read_unique w rdx first).2 (hs_read_unique w rdy second).2 am_refl
  exact ⟨z,l,u,rdz,st,fun _ sp => particle_join_quadrance w first second rdz st sp⟩

/-- Test the changes of a single operator at the two input columns
    and at every column that realizes their product spread. -/
def JoinRule (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    (𝓣 : (X → X → Prop) → (X → X → Prop) → Prop) : Prop :=
  ∀ x y z q s p t l u a b c v,
    hs_read Q e o true e x e o q s → hs_read Q e o true e y e o p t →
    hs_read Q e o true e z e o l u → am_mul Q e o s t u →
    ColumnChange Q e o K 𝓣 x a → ColumnChange Q e o K 𝓣 y b →
    ColumnChange Q e o K 𝓣 z c → am_mul Q e o s b v → IntrinsicSum Q a v c

/-- Reversing a realized composition gives agreement of the two
    orders. Conversely that agreement fixes a common multiplier of
    quadrance and hence the actual change at each joined column. -/
theorem particle_join_rule (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (four : IntrinsicSum Q t e k) (op : SharedOperator Q e o K L 𝓣) :
    JoinRule Q e o K 𝓣 ↔ OrderAgreement Q e o K 𝓣 := by
  constructor
  · intro rule x y q s p T a b u l m first second xa yb sb ta au
    obtain ⟨z,i,j,joined,st,_⟩ := particle_contrast_join w kc lp first second
    obtain ⟨c,zc⟩ := (particle_order_change w kc lp two three four op z).1
    have ac := rule x y z q s p T i j a b c u first second joined st xa yb zc sb
    have ts := aq_comm w st (ad_axis w ta)
    have bc := rule y x z p T q s i j b a c l second first joined ts yb xa zc ta
    exact (ag_rows w am_refl am_refl ((an_group w).single ac au)).mp bc
  intro agree x y z q s p T l u a b c v first second joined st xa yb zc sb
  obtain ⟨_,_,scale⟩ := (particle_order_affine w kc lp two three four op).mp agree
  obtain ⟨_,sp,_⟩ := am_total w (ad_axis w st) p
  have steps := particle_join_quadrance w first second joined st sp
  have av := raq_cross w sp (scale y p T b second yb) sb
  exact ag_distrib w steps (scale x q s a first xa) av (scale z l u c joined zc)

#print axioms particle_join_quadrance
#print axioms particle_contrast_join
#print axioms JoinRule
#print axioms particle_join_rule
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

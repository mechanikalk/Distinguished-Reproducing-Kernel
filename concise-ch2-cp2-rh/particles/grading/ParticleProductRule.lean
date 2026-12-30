import ParticleOperatorReturn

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

variable {F' G' H' A' B' C' : X → X → Prop}
variable {𝓣 : (X → X → Prop) → (X → X → Prop) → Prop}

/-- Compare acting on a product with acting on each factor.
    The two factors come from arbitrary minimal families and the
    product must occur in the span. At each point compare
    T(FG) + FG with (TF)G + F(TG) using the original unit. -/
def ProductRule (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (𝓣 : (X → X → Prop) → (X → X → Prop) → Prop) : Prop :=
  ∀ 𝒮 𝒯 F' G' H' A' B' C', SharedAtom Q e o K L 𝒮 → SharedAtom Q e o K L 𝒯 →
    𝒮 F' → 𝒯 G' → SectionSpan Q e o (fun _ => True) K H' →
    SectionProduct Q e o F' G' H' → 𝓣 F' A' → 𝓣 G' B' → 𝓣 H' C' →
    ∀ x a b c u v z p q r, F' x a → G' x b → H' x c → A' x u → B' x v → C' x z →
      am_mul Q e o u b p → am_mul Q e o a v q → IntrinsicSum Q p q r → IntrinsicSum Q z c r

/-- A section reading the unit at the unit exposes its multiplier
    there without any division. The output is a complete section. -/
theorem particle_product_read (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ri : Aligned Q e I) (rj : Aligned Q e J) (rn : Aligned Q e N) (rw : Aligned Q e W)
    (weights : ∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K I J N W F' G')
    (sec : SectionSpan Q e o (fun _ => True) K F') (hit : F' e e) :
    ∃ A', 𝓣 F' A' ∧ (SectionPower Q e o F' o → A' e I) ∧ (SectionPower Q e o F' e → A' e J) ∧
      (SectionPower Q e o F' r → A' e N) ∧ (SectionPower Q e o F' t → A' e W) := by
  obtain ⟨A',out⟩ := particle_weighted_build w kc two three ri rj rn rw sec
  obtain ⟨u,au⟩ := (particle_span w kc two three out.2.1 e).1
  have read := particle_weighted_scalar w kc lp two three ri rj rn rw out hit au
  have take : ∀ {l}, am_mul Q e o l e u → A' e l := fun {_} mul =>
    particle_section_rows w kc out.2.1 au
      (am_congr w mul (am_one_right w (ad_axis w mul)) am_refl am_refl)
  exact ⟨A',(weights _ _).mpr out,fun pow => take (read.1 pow),fun pow => take (read.2.1 pow),
    fun pow => take (read.2.2.1 pow),fun pow => take (read.2.2.2 pow)⟩

/-- The origin column is its own square. Testing that product
    gives I + e = I + I and so fixes the first multiplier. -/
theorem particle_product_unit (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (ri : Aligned Q e I) (rj : Aligned Q e J) (rn : Aligned Q e N) (rw : Aligned Q e W)
    (weights : ∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K I J N W F' G')
    (rule : ProductRule Q e o K L 𝓣) : SameRow Q I e := by
  let F' := fun x z => K x o z
  have sec := particle_column Q e o K o
  have hit : ∀ x, F' x e := fun x => (kc x o e).mpr (ac_unit w (ap_null w (ra_origin w) x)).1
  have fixed : ∀ x z, F' x z → SameRow Q e z :=
    fun x _ h => particle_section_single w kc two three sec (hit x) h
  have pow : SectionPower Q e o F' o := by
    intro s x y z sx hz
    exact ⟨e,e,rpow_zero (ad_axis w sx),am_move w am_one_left am_refl (fixed x z hz) am_refl,hit y⟩
  have square : SectionProduct Q e o F' F' F' := fun x _ _ _ a b c =>
    am_move w am_one_left (fixed x _ a) (fixed x _ b) (fixed x _ c)
  have atom := (particle_four_atoms w kc lp two three four).1
  have mem : PowerSpace Q e o K o F' := ⟨sec,pow⟩
  obtain ⟨A',out,read,_⟩ := particle_product_read w kc lp two three ri rj rn rw weights sec (hit e)
  have ai := read pow
  obtain ⟨z,ii⟩ := (an_group w).reversible.toProbeSum.total I I
  have ie := rule _ _ F' F' F' A' A' A' atom atom mem mem sec square out out out
    e e e e I I I I I z (hit e) (hit e) (hit e) ai ai ai (am_one_right w ri) am_one_left ii
  exact (an_group w).cancel ii ie am_refl

/-- The square and cube supplied by the same column give
    J + J = e + N and J + N = e + W. Both equations use
    the very same difference from the original unit to J. -/
theorem particle_product_steps (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e)
    (ri : Aligned Q e I) (rj : Aligned Q e J) (rn : Aligned Q e N) (rw : Aligned Q e W)
    (unit : SameRow Q I e)
    (weights : ∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K I J N W F' G')
    (rule : ProductRule Q e o K L 𝓣) :
    ∃ d, IntrinsicSum Q I d J ∧ IntrinsicSum Q J d N ∧ IntrinsicSum Q N d W := by
  obtain ⟨F',G',H',ff,gg,hh,fe,ge,he,_,_,_,square,cube⟩ :=
    particle_column_products w kc lp two three third
  obtain ⟨_,one,second,_⟩ := particle_four_atoms w kc lp two three four
  obtain ⟨A',out,_,a,_⟩ := particle_product_read w kc lp two three ri rj rn rw weights ff.1 fe
  obtain ⟨B',out',_,_,b,_⟩ := particle_product_read w kc lp two three ri rj rn rw weights gg.1 ge
  obtain ⟨C',out'',_,_,_,c⟩ := particle_product_read w kc lp two three ri rj rn rw weights hh.1 he
  have aj := a ff.2
  have bn := b gg.2
  have cw := c hh.2
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,jj⟩ := add J J
  obtain ⟨v,jn⟩ := add J N
  have ne := rule _ _ F' F' G' A' A' B' one one ff ff gg.1 square out out out'
    e e e e J J N J J u fe fe ge aj aj bn (am_one_right w rj) am_one_left jj
  have we := rule _ _ F' G' H' A' B' C' one second ff gg hh.1 cube out out' out''
    e e e e J N W J N v fe ge he aj bn cw (am_one_right w rj) am_one_left jn
  obtain ⟨d,ed⟩ := (an_group w).reversible.onto e J
  exact ⟨d,(ag_rows w unit am_refl am_refl).mpr ed,
    az_difference w jj (an_swap w ne) ed,az_difference w jn (an_swap w we) ed⟩

#print axioms ProductRule
#print axioms particle_product_read
#print axioms particle_product_unit
#print axioms particle_product_steps
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

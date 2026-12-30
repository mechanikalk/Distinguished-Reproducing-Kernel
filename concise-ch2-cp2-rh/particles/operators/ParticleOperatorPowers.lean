import ParticleOperatorProduct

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

/-- The same unit column supplies a linear section and both of
    its next powers. Undo the two factors of three in the column.
    Multiplication is checked at every point, including the origin. -/
theorem particle_column_products (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (third : am_mul Q e o t h e) :
    ∃ F' G' H', PowerSpace Q e o K e F' ∧ PowerSpace Q e o K r G' ∧
      PowerSpace Q e o K t H' ∧ F' e e ∧ G' e e ∧ H' e e ∧ F' o o ∧ G' o o ∧ H' o o ∧
      SectionProduct Q e o F' F' G' ∧ SectionProduct Q e o F' G' H' := by
  obtain ⟨_,B',C',D',_,bb,cc,dd,_,pb,pc,pd,_,be,ce,de,take⟩ := particle_reference w kc two three
  have ht := am_reverse w third
  have rh := ad_axis w ht
  have rt := ad_axis w third
  let F' := SectionScale Q e o h B'
  let G' := SectionScale Q e o h C'
  have ff : PowerSpace Q e o K e F' :=
    (particle_power_space w kc lp e).2.1.1 _ _ rh ⟨bb,pb⟩
  have gg : PowerSpace Q e o K r G' :=
    (particle_power_space w kc lp r).2.1.1 _ _ rh ⟨cc,pc⟩
  have eval : ∀ x a b c, ap_value Q e o x e a → am_mul Q e o a a b → am_mul Q e o a b c →
      F' x a ∧ G' x b ∧ D' x c := by
    intro x a b c ax ab ac
    obtain ⟨u,ta,_⟩ := am_total w rt a
    obtain ⟨v,tb,_⟩ := am_total w rt b
    obtain ⟨_,bu,cv,dc⟩ := take _ _ _ _ _ (particle_column_law w kc two three ax ab ac ta tb)
    exact ⟨⟨u,bu,particle_reassociate w ht ta am_one_left⟩,
      ⟨v,cv,particle_reassociate w ht tb am_one_left⟩,dc⟩
  obtain ⟨fo,go,ho⟩ := eval _ _ _ _ (ap_zero w e) am_zero_left am_zero_left
  have read : ∀ x, ∃ a b c, F' x a ∧ G' x b ∧ D' x c ∧ am_mul Q e o a a b ∧ am_mul Q e o a b c := by
    intro x
    obtain ⟨a,ax,_⟩ := ap_total w x e
    obtain ⟨b,ab,_⟩ := am_total w ax.1 a
    obtain ⟨c,ac,_⟩ := am_total w ax.1 b
    obtain ⟨fa,gb,dc⟩ := eval x a b c ax ab ac
    exact ⟨a,b,c,fa,gb,dc,ab,ac⟩
  refine ⟨F',G',D',ff,gg,⟨dd,pd⟩,⟨t,be,ht⟩,⟨t,ce,ht⟩,de,fo,go,ho,?_,?_⟩
  · intro x a b c fa fb gc
    obtain ⟨_,_,_,fu,gv,_,uv,_⟩ := read x
    exact am_move w uv (particle_section_single w kc two three ff.1 fu fa)
      (particle_section_single w kc two three ff.1 fu fb) (particle_section_single w kc two three gg.1 gv gc)
  intro x a b c fa gb dc
  obtain ⟨_,_,_,fu,gv,dz,_,uz⟩ := read x
  exact am_move w uz (particle_section_single w kc two three ff.1 fu fa)
    (particle_section_single w kc two three gg.1 gv gb) (particle_section_single w kc two three dd dz dc)

/-- Exactly one variable minimal family contains no live product
    from two variable minimal families. The witnesses for the
    other two are products of actual sections, not just sums of
    counts. -/
theorem particle_primitive (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) (third : am_mul Q e o t h e) :
    (VariableAtom Q e o K L 𝒮 ∧ ¬ ProductMember Q e o K L 𝒮) ↔ (∀ F', 𝒮 F' ↔ PowerSpace Q e o K e F') := by
  obtain ⟨F',G',H',ff,gg,hh,fe,ge,he,fo,go,_,square,cube⟩ :=
    particle_column_products w kc lp two three third
  obtain ⟨_,one,two',_,_,_,_,_,_,_,all⟩ := particle_four_atoms w kc lp two three four
  have first : VariableAtom Q e o K L (PowerSpace Q e o K e) :=
    ⟨one,F',e,e,ff,fo,fe,am_one_live w⟩
  have second : VariableAtom Q e o K L (PowerSpace Q e o K r) :=
    ⟨two',G',e,e,gg,go,ge,am_one_live w⟩
  constructor
  · rintro ⟨atom,no⟩
    rcases all 𝒮 atom.1 with blank | lin | quad | cub
    · obtain ⟨j,order,nj,same⟩ := particle_variable_order w kc lp two three four atom
      exact False.elim (nj ((particle_sector_equal w kc two three order).mp
        (fun A' => (same A').symm.trans (blank A'))))
    · exact lin
    · exact False.elim (no ⟨_,_,F',F',G',e,e,first,first,ff,ff,(quad _).mpr gg,ge,am_one_live w,square⟩)
    exact False.elim (no ⟨_,_,F',G',H',e,e,first,second,ff,gg,(cub _).mpr hh,he,am_one_live w,cube⟩)
  intro same
  have order : SectionOrder Q e o K e := ⟨F',ff.1,⟨e,e,fe,am_one_live w⟩,ff.2⟩
  exact ⟨⟨(particle_atoms w kc lp two three four).mpr ⟨e,order,same⟩,
    F',e,e,(same F').mpr ff,fo,fe,am_one_live w⟩,particle_linear_indivisible w kc lp two three four same⟩

#print axioms particle_column_products
#print axioms particle_primitive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

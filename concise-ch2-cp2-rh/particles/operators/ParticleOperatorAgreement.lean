import ParticleOperator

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

/-- The inputs on which two equivariant operators agree form
    an invariant space. Here agreement has a common output witness. -/
theorem particle_operator_equalizer (op : SharedOperator Q e o K L 𝓣) (op' : SharedOperator Q e o K L 𝓤) :
    SharedSpace Q e o K L (fun F' => ∃ G', 𝓣 F' G' ∧ 𝓤 F' G') := by
  obtain ⟨_,source,_,eq,mul,add,move⟩ := op
  obtain ⟨_,_,_,eq',mul',add',move'⟩ := op'
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · rintro F' ⟨G',fg,_⟩
    exact (source _ _ fg).1
  · rintro a F' ra ⟨G',fg,fg'⟩
    exact ⟨_,mul a F' G' ra fg,mul' _ _ _ ra fg'⟩
  · rintro F' H' ⟨G',fg,fg'⟩ ⟨J',hj,hj'⟩
    exact ⟨_,add _ _ _ _ fg hj,add' _ _ _ _ fg' hj'⟩
  · rintro F' H' ⟨G',fg,fg'⟩ same
    have refl : Equivalent G' G' := fun _ _ => Iff.rfl
    exact ⟨G',eq _ _ _ _ fg same refl,eq' _ _ _ _ fg' same refl⟩
  rintro R' F' H' kr lr ⟨G',fg,fg'⟩ fh
  obtain ⟨J',_,gj⟩ := section_image (B:=fun _ => True) kr (fun _ => Iff.rfl) (source _ _ fg).2
  exact ⟨J',move _ _ _ _ _ kr lr fg fh gj,move' _ _ _ _ _ kr lr fg' fh gj⟩

/-- The unit column is cyclic. It contains a live component of
    every order, and each generates its entire minimal family. -/
theorem particle_unit_cyclic (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (space : SharedSpace Q e o K L 𝒮) (mem : 𝒮 (fun u z => K u e z)) :
    ∀ F', SectionSpan Q e o (fun _ => True) K F' → 𝒮 F' := by
  obtain ⟨A',B',C',D',aa,bb,cc,dd,pa,pb,pc,pd,ae,be,ce,de,parts⟩ := particle_reference w kc two three
  obtain ⟨sa,sb,sc,sd⟩ := particle_space_split w kc lp two three space mem aa bb cc dd parts
  have ne := am_one_live w
  have nt := roc_live w (rc_succ (count_one w) two) three
  intro F' sec
  obtain ⟨G',H',I',J',gg,hh,ii,jj,pg,ph,pi,pj,_,join,_⟩ := (particle_direct_sum w kc two three).1 F' sec
  have sg := particle_generate (G':=G') w kc lp two three four space sa pa ae ne ⟨gg,pg⟩
  have sh := particle_generate (G':=H') w kc lp two three four space sb pb be nt ⟨hh,ph⟩
  have si := particle_generate (G':=I') w kc lp two three four space sc pc ce nt ⟨ii,pi⟩
  have sj := particle_generate (G':=J') w kc lp two three four space sd pd de ne ⟨jj,pj⟩
  have add := space.2.1.2
  exact space.2.2.1 _ _ (add _ _ (add _ _ sg si) (add _ _ sh sj)) (fun x z => (join x z).symm)

/-- One common output on the unit column determines the full graph. -/
theorem particle_operator_agree (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) (op : SharedOperator Q e o K L 𝓣) (op' : SharedOperator Q e o K L 𝓤)
    (one : 𝓣 (fun u z => K u e z) G') (other : 𝓤 (fun u z => K u e z) G') :
    ∀ F' H', 𝓣 F' H' ↔ 𝓤 F' H' := by
  have agree := particle_unit_cyclic w kc lp two three four (particle_operator_equalizer op op')
    ⟨G',one,other⟩
  intro F' H'
  have refl : Equivalent F' F' := fun _ _ => Iff.rfl
  constructor
  · intro out
    obtain ⟨_,fg,fg'⟩ := agree _ (op.2.1 _ _ out).1
    exact op'.2.2.2.1 _ _ _ _ fg' refl (op.2.2.1 _ _ _ fg out)
  intro out
  obtain ⟨_,fg,fg'⟩ := agree _ (op'.2.1 _ _ out).1
  exact op.2.2.2.1 _ _ _ _ fg refl (op'.2.2.1 _ _ _ fg' out)

#print axioms particle_operator_equalizer
#print axioms particle_unit_cyclic
#print axioms particle_operator_agree
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

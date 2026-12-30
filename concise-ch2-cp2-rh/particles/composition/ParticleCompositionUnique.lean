import ParticleCompositionSum

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The unit section supplies its own square, forcing its reading
    to vanish even though no value on constants was prescribed. -/
theorem particle_composition_constant (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (rule : ProductReading Q e o K L Φ) : Φ o o o := by
  obtain ⟨H',ph,wh,all⟩ := particle_line_constant w kc lp two three
  have pos : Position Q e o K o o :=
    (particle_line_domain w kc two three four o o).mpr (.inl ⟨am_refl,am_refl⟩)
  obtain ⟨a,ha,only⟩ := rule.1 o o pos
  have prod : SectionProduct Q e o H' H' H' := by
    intro x i j k hi hj hk
    have eq := fun {z} (h : H' x z) => particle_section_single w kc two three ph.1 (all x) h
    exact am_move w am_one_left (eq hi) (eq hj) (eq hk)
  have law := an_group w
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨b,aa⟩ := law.reversible.toProbeSum.total a a
  have oo := (zero o).1
  have hb := rule.2.2 _ _ _ _ _ _ _ _ _ _ _ _ ph wh ph wh ph.1
    ⟨e,e,all e,am_one_live w⟩ prod oo oo ha ha aa
  exact rule.2.1 _ _ _ _ _ _ am_refl am_refl (law.cancel aa (zero a).2 (only b hb)) ha

/-- Agreement at the two first-order reports suffices. Each extension
    step below uses a product in the span, live at the common input.
    Exhaustion uses the entire thermal projection domain. -/
theorem particle_composition_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (left : ProductReading Q e o K L Φ) (right : ProductReading Q e o K L Ψ)
    (na : Φ e o n) (pb : Φ e e p) (na' : Ψ e o n) (pb' : Ψ e e p) :
    ∀ j i, Position Q e o K j i → ∀ z, Φ j i z ↔ Ψ j i z := by
  obtain ⟨x,H',F',G',A',B',C',D',U',V',W',_,_,_,_,hf,hg,ha,hb,hc,hd,hu,hv,hw,
    ff,fg,gg,fa,fb,fc,gc,_⟩ := particle_line_ten w kc lp two three
  let share := fun j i => ∃ z, Φ j i z ∧ Ψ j i z
  let hit := fun j i (T' : X → X → Prop) =>
    PowerSpace Q e o K j T' ∧ AxisWeight Q e o K L i T' ∧ T' x e
  have next : ∀ {F' G' H' : X → X → Prop} {i j m l u v},
      hit i m F' → hit j l G' → hit u v H' → SectionProduct Q e o F' G' H' →
      IntrinsicSum Q i j u → IntrinsicSum Q m l v → share i m → share j l → share u v := by
    rintro F' G' H' i j m l u v pa pc pd prod ij ml ⟨a,a1,a2⟩ ⟨b,b1,b2⟩
    obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
    have step : ∀ {Θ : X → X → X → Prop}, ProductReading Q e o K L Θ →
        Θ i m a → Θ j l b → Θ u v c :=
      fun rule first second => rule.2.2 _ _ _ _ _ _ _ _ _ _ _ _ pa.1 pa.2.1 pc.1 pc.2.1 pd.1.1
        ⟨x,e,pd.2.2,am_one_live w⟩ prod ij ml first second ab
    exact ⟨c,step left a1 b1,step right a2 b2⟩
  have origin : share o o := ⟨o,particle_composition_constant w kc lp two three four left,
    particle_composition_constant w kc lp two three four right⟩
  have first : share e o := ⟨n,na,na'⟩
  have second : share e e := ⟨p,pb,pb'⟩
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have aa := next hf hf ha ff two (zero o).1 first first
  have ab := next hf hg hb fg two (zero e).1 first second
  have bb := next hg hg hc gg two two second second
  have et := an_swap w three
  have aaa := next hf ha hd fa et (zero o).1 first aa
  have aab := next hf hb hu fb et (zero e).1 first ab
  have abb := next hf hc hv fc et (zero r).1 first bb
  have bbb := next hg hc hw gc et et second bb
  intro j i pos z
  have transfer : ∀ {l m}, SameRow Q j l → SameRow Q i m → share l m → (Φ j i z ↔ Ψ j i z) := by
    rintro l m jl im ⟨u,h1,h2⟩
    have p1 := left.2.1 _ _ _ _ _ _ (am_rev jl) (am_rev im) am_refl h1
    have p2 := right.2.1 _ _ _ _ _ _ (am_rev jl) (am_rev im) am_refl h2
    exact ⟨fun h => right.2.1 _ _ _ _ _ _ am_refl am_refl
      (particle_composition_single left pos p1 h) p2,
      fun h => left.2.1 _ _ _ _ _ _ am_refl am_refl (particle_composition_single right pos p2 h) p1⟩
  rcases (particle_line_domain w kc two three four j i).mp pos with
      ⟨jo,io⟩|⟨je,io|ie⟩|⟨jr,io|ie|ir⟩|⟨jt,io|ie|ir|it⟩
  · exact transfer jo io origin
  · exact transfer je io first
  · exact transfer je ie second
  · exact transfer jr io aa
  · exact transfer jr ie ab
  · exact transfer jr ir bb
  · exact transfer jt io aaa
  · exact transfer jt ie aab
  · exact transfer jt ir abb
  exact transfer jt it bbb

#print axioms particle_composition_constant
#print axioms particle_composition_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

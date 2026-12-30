import ParticleCompositionSelect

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

/-- Values on the entire report domain. The only variable position
    with a zero value belongs to the cubic with one transverse factor. -/
theorem particle_composition_neutral (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (tn : am_mul Q e o t n g) (tp : am_mul Q e o t p r)
    (td : am_mul Q e o t d e) (rn : Aligned Q e n) (gap : IntrinsicSum Q e n p)
    (np : IntrinsicSum Q n p d) (dn : IntrinsicSum Q d n o)
    (rule : ProductReading Q e o K L Φ)
    (values : ∀ j i, Position Q e o K j i → ∀ z, Φ j i z ↔ ∃ y, am_mul Q e o n j y ∧ IntrinsicSum Q y i z) :
    Φ o o o ∧ Φ e o n ∧ Φ e e p ∧
    (∃ m v, IntrinsicSum Q n n m ∧ IntrinsicSum Q p p v ∧
      Φ r o m ∧ Φ r e d ∧ Φ r r v ∧ IntrinsicSum Q p m o ∧ IntrinsicSum Q n d o) ∧
    Φ t o g ∧ Φ t e o ∧ Φ t r e ∧ Φ t t r ∧
    (∀ j i, Position Q e o K j i →
      (Φ j i o ↔ (SameRow Q j o ∧ SameRow Q i o) ∨ (SameRow Q j t ∧ SameRow Q i e))) := by
  have law := an_group w
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  have dom := particle_line_domain w kc two three four
  have lo : ∀ {i}, SameRow Q i o ∨ SameRow Q i e →
      Position Q e o K e i := fun hi => (dom _ _).mpr (.inr (.inl ⟨am_refl,hi⟩))
  have mid : ∀ {i}, SameRow Q i o ∨ SameRow Q i e ∨ SameRow Q i r →
      Position Q e o K r i := fun hi => (dom _ _).mpr (.inr (.inr (.inl ⟨am_refl,hi⟩)))
  have top : ∀ {i}, SameRow Q i o ∨ SameRow Q i e ∨ SameRow Q i r ∨ SameRow Q i t →
      Position Q e o K t i := fun hi => (dom _ _).mpr (.inr (.inr (.inr ⟨am_refl,hi⟩)))
  have start : Position Q e o K o o := (dom _ _).mpr (.inl ⟨am_refl,am_refl⟩)
  have orig : Φ o o o := (values _ _ start o).mpr ⟨o,am_zero_right w rn,(zero o).1⟩
  have low : Φ e o n := (values _ _ (lo (.inl am_refl)) n).mpr
    ⟨n,am_one_right w rn,(zero n).2⟩
  have high : Φ e e p := (values _ _ (lo (.inr am_refl)) p).mpr
    ⟨n,am_one_right w rn,an_swap w gap⟩
  obtain ⟨m,nn⟩ := law.reversible.toProbeSum.total n n
  obtain ⟨v,pp⟩ := law.reversible.toProbeSum.total p p
  have nm := aq_comm w ((ri_double w two).mpr nn) rn
  have md := az_rotate w gap nn (an_swap w np)
  have mv := raq_medial w (an_swap w gap) (an_swap w gap) nn two pp
  have pm := az_rotate w (an_swap w np) nn dn
  have first : Φ r o m := (values _ _ (mid (.inl am_refl)) m).mpr ⟨m,nm,(zero m).2⟩
  have second : Φ r e d :=
    (values _ _ (mid (.inr (.inl am_refl))) d).mpr ⟨m,nm,an_swap w md⟩
  have third : Φ r r v := (values _ _ (mid (.inr (.inr am_refl))) v).mpr ⟨m,nm,mv⟩
  have cube : ∀ {i z}, Position Q e o K t i → IntrinsicSum Q e z i → Φ t i z :=
    fun pos sum => (values _ _ pos _).mpr ((particle_composition_cubic w neg tn rn).mpr sum)
  have aaa := cube (top (.inl am_refl)) neg
  have aab := cube (top (.inr (.inl am_refl))) (zero e).2
  have abb := cube (top (.inr (.inr (.inl am_refl)))) two
  have bbb := cube (top (.inr (.inr (.inr am_refl)))) (an_swap w three)
  refine ⟨orig,low,high,⟨m,v,nn,pp,first,second,third,pm,an_swap w dn⟩,aaa,aab,abb,bbb,?_⟩
  have nr := ri_two_live w two
  have ng := (an_axis w neg).2
  have nonzero : ∀ {a b}, am_mul Q e o t a b → (¬ SameRow Q b o) → ¬ SameRow Q a o :=
    fun mult live eq => live ((am_zero w mult).mpr (.inr eq))
  have nnz := nonzero tn ng
  have npz := nonzero tp nr
  have nz2 : ∀ {a b}, IntrinsicSum Q a a b → (¬ SameRow Q a o) → ¬ SameRow Q b o :=
    fun sum live eq => Or.elim ((am_zero w ((ri_double w two).mpr sum)).mp eq) nr live
  intro j i pos
  constructor
  · intro blank
    have test : ∀ {u l a}, SameRow Q j u → SameRow Q i l → Φ u l a → (¬ SameRow Q a o) → False :=
      fun ju il hit no => no (particle_composition_single rule pos
        (rule.2.1 _ _ _ _ _ _ (am_rev ju) (am_rev il) am_refl hit) blank)
    rcases (dom j i).mp pos with
      ⟨jo,io⟩|⟨je,io|ie⟩|⟨jr,io|ie|ir⟩|⟨jt,io|ie|ir|it⟩
    · exact .inl ⟨jo,io⟩
    · exact False.elim (test je io low nnz)
    · exact False.elim (test je ie high npz)
    · exact False.elim (test jr io first (nz2 nn nnz))
    · exact False.elim (test jr ie second (nonzero td (am_one_live w)))
    · exact False.elim (test jr ir third (nz2 pp npz))
    · exact False.elim (test jt io aaa ng)
    · exact .inr ⟨jt,ie⟩
    · exact False.elim (test jt ir abb (am_one_live w))
    exact False.elim (test jt it bbb nr)
  rintro (⟨jo,io⟩|⟨jt,ie⟩)
  · exact rule.2.1 _ _ _ _ _ _ (am_rev jo) (am_rev io) am_refl orig
  exact rule.2.1 _ _ _ _ _ _ (am_rev jt) (am_rev ie) am_refl aab

#print axioms particle_composition_neutral
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

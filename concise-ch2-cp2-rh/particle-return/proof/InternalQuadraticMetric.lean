import InternalProducts

set_option autoImplicit false
set_option genInjectivity false

-- ParticleCyclicSeed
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

/-- Equal coefficients give three units at the original probe and
    zero at each image. Scaling by the recovered inverse of three
    isolates the original point without changing either zero. -/
theorem particle_cyclic_seed (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (td : am_mul Q e o t d e) (rd : Aligned Q e d)
    (row : BlockTwo Q e o f x e e e o) (left : BlockTwo Q e o f y m e n o)
    (right : BlockTwo Q e o f z n e m o) :
    ∃ H', PowerSpace Q e o K r H' ∧ PlaneFit Q e o H' (BlockTwo Q e o f) d d d o ∧
      H' x e ∧ H' y o ∧ H' z o := by
  obtain ⟨H',sh,power,fit⟩ := (particle_block_realize w kc two three).2.1 d d d rd rd rd
  have axes : Aligned Q e m ∧ Aligned Q e n := by
    obtain ⟨_,_,_,_,_,_,_,terms,_⟩ := left
    obtain ⟨rm,_,rn,_⟩ := particle_plane_aligned w terms
    exact ⟨rm,rn⟩
  have eo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2
  have center : Blend Q e o e e e o e e e o t :=
    ⟨e,e,e,o,r,e,am_one_left,am_one_left,am_one_left,am_zero_left,two,eo,three⟩
  have side : ∀ {a b}, Aligned Q e a → Aligned Q e b → IntrinsicSum Q a b g →
      Blend Q e o a e b o e e e o o := by
    intro a b ra rb ab
    exact ⟨a,e,b,o,g,e,am_one_right w ra,am_one_left,am_one_right w rb,am_zero_left,
      ab,eo,an_swap w neg⟩
  have de := am_one_right w rd
  have dz := am_zero_right w rd
  exact ⟨H',⟨sh,power⟩,fit,
    particle_coupling_read w kc sh fit row
      (particle_blend_scale w center de de de dz (am_reverse w td)),
    particle_coupling_read w kc sh fit left
      (particle_blend_scale w (side axes.1 axes.2 mn) de de de dz dz),
    particle_coupling_read w kc sh fit right
      (particle_blend_scale w (side axes.2 axes.1 (an_swap w mn)) de de de dz dz)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCyclicFirst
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

/-- Moving only the second argument carries the full outer table.
    The primitive factor stays the same throughout. -/
theorem particle_cyclic_outer (move : SectionMove R' H' I') :
    ∀ u v, R' u v → ∀ x, ∀ z, OuterReading Q e o F' H' x u z ↔
      OuterReading Q e o F' I' x v z := by
  intro u v uv x z
  constructor
  · rintro ⟨a,b,fa,hb,ab⟩
    exact ⟨a,b,fa,(move uv b).mp hb,ab⟩
  rintro ⟨a,b,fa,ib,ab⟩
  exact ⟨a,b,fa,(move uv b).mpr ib,ab⟩


/-- At a fixed primitive weight the same three probes distinguish
    the entire two-input table. Each proposed triple occurs. -/
theorem particle_cyclic_first (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (iso : ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      ∃ H', PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
        ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J')
    (oi : SectionOrder Q e o K i)
    (hf : PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L i F' ∧ F' x e) :
    let reads := fun Φ : X → X → X → Prop => Coupling Q e o t K Φ ∧
      ∀ y, AxisWeight Q e o K L i (fun v z => Φ v y z)
    (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      ∃ Φ, reads Φ ∧ Φ x x a ∧ Φ x y b ∧ Φ x z c ∧
        ∀ Ψ, reads Ψ → Ψ x x a → Ψ x y b → Ψ x z c → ∀ u, Equivalent (Φ u) (Ψ u)) ∧
    (∀ H', PowerSpace Q e o K r H' → reads (OuterReading Q e o F' H') ∧
      Equivalent (OuterReading Q e o F' H' x) H') ∧
    (∀ Φ, reads Φ → ∀ u, Equivalent (Φ u) (OuterReading Q e o F' (Φ x) u)) := by
  intro reads
  obtain ⟨make,extract⟩ := particle_coupling_weight w kc lp two three four select i F' x hf.1 hf.2.2 oi hf.2.1
  have outer : ∀ H', PowerSpace Q e o K r H' → reads (OuterReading Q e o F' H') ∧
      Equivalent (OuterReading Q e o F' H' x) H' := by
    intro H' ph
    obtain ⟨test,weight,same⟩ := make H' ph
    exact ⟨⟨test,weight⟩,same⟩
  have lift : ∀ H' I', Equivalent H' I' → ∀ u, Equivalent (OuterReading Q e o F' H' u)
      (OuterReading Q e o F' I' u) := by
    intro H' I' hi u v t
    constructor
    · rintro ⟨a,b,fa,hb,ab⟩
      exact ⟨a,b,fa,(hi v b).mp hb,ab⟩
    rintro ⟨a,b,fa,ib,ab⟩
    exact ⟨a,b,fa,(hi v b).mpr ib,ab⟩
  have recover : ∀ Φ, reads Φ → ∀ u, Equivalent (Φ u) (OuterReading Q e o F' (Φ x) u) := by
    rintro Φ ⟨test,weight⟩
    obtain ⟨H',ph,eq,_⟩ := (extract Φ test).mp weight
    have same := (outer H' ph).2
    have rev : Equivalent H' (Φ x) := fun y v => ((eq x y v).trans (same y v)).symm
    exact fun u y v => (eq u y v).trans (lift H' (Φ x) rev u y v)
  refine ⟨?_,outer,recover⟩
  intro a b c ra rb rc
  obtain ⟨H',ph,ha,hb,hc,unique⟩ := iso a b c ra rb rc
  obtain ⟨test,eq⟩ := outer H' ph
  refine ⟨_,test,(eq x a).mpr ha,(eq y b).mpr hb,(eq z c).mpr hc,?_⟩
  intro Ψ trial ja jb jc u v q
  have same := unique (Ψ x) (((select Ψ).mp trial.1).2 x) ja jb jc
  exact (lift H' (Ψ x) same u v q).trans (recover Ψ trial u v q).symm

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCyclicSum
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

/-- The two exchanged rows have outer weights summing to the
    negative unit. Adding the unweighted row therefore leaves just
    three copies of the middle reading. -/
theorem particle_cyclic_sum (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k)
    (row : Blend Q e o e e e o i j k o x)
    (left : Blend Q e o m e n o i j k o y)
    (right : Blend Q e o n e m o i j k o z)
    (yz : IntrinsicSum Q y z u) (total : IntrinsicSum Q x u v) :
    am_mul Q e o t j v := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have oo := (zero o).1
  have pair := particle_blend_add w (particle_blend_swap w ri rj rk (am_null w) left)
    (particle_blend_swap w ri rj rk (am_null w) right) mn two (an_swap w mn) oo yz
  have sum := particle_blend_add w (particle_blend_swap w ri rj rk (am_null w) row)
    pair neg (an_swap w three) neg oo total
  obtain ⟨b,tj,_⟩ := am_total w (an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three) j
  have middle : Blend Q e o i j k o o t o o b :=
    ⟨o,b,o,o,o,b,am_zero_right w ri,aq_comm w tj rj,am_zero_right w rk,am_zero_left,
      oo,(zero b).2,(zero b).1⟩
  exact am_move w tj am_refl am_refl (particle_blend_same w middle sum)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCyclicEdges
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

/-- Multiply each exchanged row by the reciprocal of its first
    weight. All three first weights now agree, while the other
    two columns each sum to zero. -/
theorem particle_cyclic_edges (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (mm : am_mul Q e o m m n) (nn : am_mul Q e o n n m) (prod : am_mul Q e o m n e)
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k)
    (row : Blend Q e o e e e o i j k o x)
    (left : Blend Q e o m e n o i j k o y)
    (right : Blend Q e o n e m o i j k o z)
    (uy : am_mul Q e o n y A) (vz : am_mul Q e o m z B)
    (total : ∃ u, IntrinsicSum Q A B u ∧ IntrinsicSum Q x u v) :
    am_mul Q e o t i v := by
  obtain ⟨u,ab,xu⟩ := total
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have oo := (zero o).1
  have rm := ad_axis w mm
  have rn := ad_axis w nn
  have first := particle_blend_scale w (particle_blend_swap w ri rj rk (am_null w) left)
    (am_reverse w prod) (am_one_right w rn) nn (am_zero_right w rn) uy
  have second := particle_blend_scale w (particle_blend_swap w ri rj rk (am_null w) right)
    prod (am_one_right w rm) mm (am_zero_right w rm) vz
  have pair := particle_blend_add w first second two (an_swap w mn) mn oo ab
  have sum := particle_blend_add w (particle_blend_swap w ri rj rk (am_null w) row)
    pair (an_swap w three) neg neg oo xu
  obtain ⟨b,ti,_⟩ := am_total w (an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three) i
  have edge : Blend Q e o i j k o t o o o b :=
    ⟨b,o,o,o,b,o,aq_comm w ti ri,am_zero_right w rj,am_zero_right w rk,am_zero_left,
      (zero b).2,oo,(zero b).2⟩
  exact am_move w ti am_refl am_refl (particle_blend_same w edge sum)


/-- Reverse the two outer slots and their reciprocal weights together.
    The same recovery now reads the last slot. -/
theorem particle_cyclic_last (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (mm : am_mul Q e o m m n) (nn : am_mul Q e o n n m) (prod : am_mul Q e o m n e)
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k)
    (row : Blend Q e o e e e o i j k o x)
    (left : Blend Q e o m e n o i j k o y)
    (right : Blend Q e o n e m o i j k o z)
    (uy : am_mul Q e o m y A) (vz : am_mul Q e o n z B)
    (total : ∃ u, IntrinsicSum Q A B u ∧ IntrinsicSum Q x u v) :
    am_mul Q e o t k v := by
  have flip : ∀ {a b z}, Blend Q e o a e b o i j k o z → Blend Q e o b e a o k j i o z := by
    rintro a b z ⟨_,_,_,_,_,_,ai,ej,bk,oo,ik,jl,rs⟩
    exact ⟨_,_,_,_,_,_,bk,ej,ai,oo,an_swap w ik,jl,rs⟩
  exact particle_cyclic_edges w two three neg (an_swap w mn) nn mm (am_reverse w prod)
    rk rj ri (flip row) (flip left) (flip right) uy vz total

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCyclicRecover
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

/-- Read the fitted coefficient equation at any specified output
    representative of the section. -/
theorem particle_cyclic_read (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (hit : H' x a)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o)
    (point : BlockTwo Q e o f x A B C o) : Blend Q e o A B C o i j k o a := by
  obtain ⟨v,hv,eval⟩ := fit x A B C o point
  exact particle_blend_weights w eval am_refl am_refl am_refl am_refl
    (particle_section_single w kc two three ph.1 hv hit)


/-- Each measured triple fixes three scaled coefficients. The sum
    without weights measures the component fixed by the two motions. -/
theorem particle_cyclic_recover (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (mm : am_mul Q e o m m n) (nn : am_mul Q e o n n m) (prod : am_mul Q e o m n e)
    (row : BlockTwo Q e o f x e e e o) (left : BlockTwo Q e o f y m e n o)
    (right : BlockTwo Q e o f z n e m o)
    (ph : PowerSpace Q e o K r H') (ha : H' x a) (hb : H' y b) (hc : H' z c)
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o) :
    (∀ A B u v, am_mul Q e o n b A → am_mul Q e o m c B → IntrinsicSum Q A B u →
      IntrinsicSum Q a u v → am_mul Q e o t i v) ∧
    (∀ u v, IntrinsicSum Q b c u → IntrinsicSum Q a u v → am_mul Q e o t j v) ∧
    (∀ A B u v, am_mul Q e o m b A → am_mul Q e o n c B → IntrinsicSum Q A B u →
      IntrinsicSum Q a u v → am_mul Q e o t k v) := by
  have h := particle_cyclic_read w kc two three ph ha fit row
  have l := particle_cyclic_read w kc two three ph hb fit left
  have p := particle_cyclic_read w kc two three ph hc fit right
  exact ⟨fun _ _ u _ na mb ab av =>
    particle_cyclic_edges w two three neg mn mm nn prod ri rj rk h l p na mb ⟨u,ab,av⟩,
    fun _ _ => particle_cyclic_sum w two three neg mn ri rj rk h l p,
    fun _ _ u _ ma nb ab av =>
      particle_cyclic_last w two three neg mn mm nn prod ri rj rk h l p ma nb ⟨u,ab,av⟩⟩


/-- Uniqueness uses only the common probes and the nonzero count.
    There is no choice of an interpolation basis in the proof. -/
theorem particle_cyclic_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (mm : am_mul Q e o m m n) (nn : am_mul Q e o n n m) (prod : am_mul Q e o m n e)
    (td : am_mul Q e o t d e)
    (row : BlockTwo Q e o f x e e e o) (left : BlockTwo Q e o f y m e n o)
    (right : BlockTwo Q e o f z n e m o) :
    ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J' := by
  intro H' J' a b c ph pj ha hb hc ja jb jc
  obtain ⟨i,j,k,ri,rj,rk,fit⟩ := (particle_block_complete w kc two three ph.1).2.2.1 ph.2
  obtain ⟨I,J,N,rI,rJ,rN,other⟩ := (particle_block_complete w kc two three pj.1).2.2.1 pj.2
  obtain ⟨fi,fj,fk⟩ := particle_cyclic_recover w kc two three neg mn mm nn prod row left right
    ph ha hb hc ri rj rk fit
  obtain ⟨gi,gj,gk⟩ := particle_cyclic_recover w kc two three neg mn mm nn prod row left right
    pj ja jb jc rI rJ rN other
  have nt : ¬ SameRow Q t o := fun h => am_one_live w (am_congr w td am_zero_left h am_refl)
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,bc⟩ := add b c
  obtain ⟨v,av⟩ := add a u
  have middle := (am_cancel w nt (fj u v bc av) (gj u v bc av)).mpr am_refl
  have eq : ∀ m n i j, Aligned Q e m → Aligned Q e n →
      (∀ A B u v, am_mul Q e o m b A → am_mul Q e o n c B → IntrinsicSum Q A B u →
        IntrinsicSum Q a u v → am_mul Q e o t i v) →
      (∀ A B u v, am_mul Q e o m b A → am_mul Q e o n c B → IntrinsicSum Q A B u →
        IntrinsicSum Q a u v → am_mul Q e o t j v) → SameRow Q i j := by
    intro m n i j rm rn l p
    obtain ⟨A,mb,_⟩ := am_total w rm b
    obtain ⟨B,nc,_⟩ := am_total w rn c
    obtain ⟨q,ab⟩ := add A B
    obtain ⟨s,aq⟩ := add a q
    exact (am_cancel w nt (l A B q s mb nc ab aq) (p A B q s mb nc ab aq)).mpr am_refl
  have rm := ad_axis w mm
  have rn := ad_axis w nn
  exact particle_fit_same w kc two three _ (particle_block_two w two).1 ph.1 pj.1 fit other
    ⟨eq n m i I rn rm fi gi,middle,eq m n k N rm rn fk gk,am_refl⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCyclicSynthesis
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

/-- Prescribe the three responses independently using the three unit
    readings. The original table is recovered on all points. -/
theorem particle_cyclic_synthesis (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (pu : PowerSpace Q e o K r U') (pv : PowerSpace Q e o K r V') (pw : PowerSpace Q e o K r W')
    (ux : U' x e) (uy : U' y o) (uz : U' z o) (vx : V' x o) (vy : V' y e) (vz : V' z o)
    (wx : W' x o) (wy : W' y o) (wz : W' z e) :
    ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      let H' := SectionAdd Q (SectionScale Q e o a U')
        (SectionAdd Q (SectionScale Q e o b V') (SectionScale Q e o c W'))
      PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
      ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J' := by
  intro a b c ra rb rc H'
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have oo := (zero o).1
  obtain ⟨mul,add⟩ := (particle_power_space w kc lp r).2.1
  have ph : PowerSpace Q e o K r H' :=
    add _ _ (mul a _ ra pu) (add _ _ (mul b _ rb pv) (mul c _ rc pw))
  have ax : H' x a := ⟨a,o,⟨e,ux,am_one_right w ra⟩,
    ⟨o,o,⟨o,vx,am_zero_right w rb⟩,⟨o,wx,am_zero_right w rc⟩,oo⟩,(zero a).2⟩
  have by' : H' y b := ⟨o,b,⟨o,uy,am_zero_right w ra⟩,
    ⟨b,o,⟨e,vy,am_one_right w rb⟩,⟨o,wy,am_zero_right w rc⟩,(zero b).2⟩,(zero b).1⟩
  have cz : H' z c := ⟨o,c,⟨o,uz,am_zero_right w ra⟩,
    ⟨o,c,⟨o,vz,am_zero_right w rb⟩,⟨e,wz,am_one_right w rc⟩,(zero c).1⟩,(zero c).1⟩
  exact ⟨ph,ax,by',cz,fun J' pj => unique H' J' a b c ph pj ax by' cz⟩


/-- The invariant mixed product is exactly the sum, with coefficient
    one for each of the three sections. -/
theorem particle_cyclic_total (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (pu : PowerSpace Q e o K r U') (pv : PowerSpace Q e o K r V') (pw : PowerSpace Q e o K r W')
    (ux : U' x e) (uy : U' y o) (uz : U' z o) (vx : V' x o) (vy : V' y e) (vz : V' z o)
    (wx : W' x o) (wy : W' y o) (wz : W' z e)
    (pb : PowerSpace Q e o K r B') (bx : B' x e) (by' : B' y e) (bz : B' z e) :
    Equivalent (SectionAdd Q U' (SectionAdd Q V' W')) B' := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have add := (particle_power_space w kc lp r).2.1.2
  exact unique _ _ e e e (add _ _ pu (add _ _ pv pw)) pb
    ⟨e,o,ux,⟨o,o,vx,wx,(zero o).1⟩,(zero e).2⟩
    ⟨o,e,uy,⟨e,o,vy,wy,(zero e).2⟩,(zero e).1⟩
    ⟨o,e,uz,⟨o,e,vz,wz,(zero e).1⟩,(zero e).1⟩ bx by' bz


/-- In this frame all three sections are pairwise distinct, even up to
    multiplication by an arbitrary scalar. -/
theorem particle_cyclic_apart (w : rw_marked Q e o f M D₀ P)
    (hz : H' x o) (iz : I' x e) : ¬ ∃ a, SectionRatio Q e o H' I' a := by
  rintro ⟨a,ratio⟩
  have oe := ratio x o e hz iz
  exact am_one_live w (am_congr w oe (am_zero_right w (ad_axis w oe)) am_refl am_refl)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCyclicStep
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

/-- The next forward image and the inverse image are opposite points.
    A quadratic section has the same readings at those points. -/
theorem particle_cyclic_step (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z) (ph : PowerSpace Q e o K r H') :
    ∀ u, R' y u → ∀ b, H' u b ↔ H' z b := by
  intro u yu
  have inv := particle_factor_inverse w kc lp ck dk back
  have cyc : ∀ x y z, R' x y → R' y z → IntrinsicSum Q x z y :=
    fun x y z xy yz => an_swap w (back y z x yz ((inv x y).mp xy))
  have zu := particle_factor_three w cyc ((inv z x).mpr xz) xy yu
  have gg := sign_unit w neg
  have even := particle_power_gain w ph.2 (rpow_succ (rpow_one w (ad_axis w gg)) two gg)
  have carry : ∀ b, H' z b → H' u b := by
    intro b hb
    obtain ⟨c,bc,hc⟩ := even z u b ((an_left w neg).mpr zu) hb
    exact particle_section_rows w kc ph.1 hc (am_congr w bc am_one_left am_refl am_refl)
  intro b
  refine ⟨?_,carry b⟩
  intro hb
  obtain ⟨a,ha⟩ := (particle_span w kc two three ph.1 z).1
  exact particle_section_rows w kc ph.1 ha
    (particle_section_single w kc two three ph.1 (carry a ha) hb)


/-- Pullback by the forward motion rotates the three quadratic readings.
    Only the original section needs a power law. -/
theorem particle_cyclic_rotation (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z) (ph : PowerSpace Q e o K r H')
    (pull : ∀ x y z, R' x y → (I' x z ↔ H' y z)) :
    (∀ b, I' x b ↔ H' y b) ∧ (∀ b, I' y b ↔ H' z b) ∧ (∀ b, I' z b ↔ H' x b) := by
  obtain ⟨u,yu⟩ := ck.total y
  have step := particle_cyclic_step w kc lp two three neg ck dk back xy xz ph u yu
  have zx := (particle_factor_inverse w kc lp ck dk back z x).mpr xz
  exact ⟨fun b => pull x y b xy,fun b => (pull y u b yu).trans (step b),fun b => pull z x b zx⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCyclicRotate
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

/-- Once three probes determine the section, rotating the measured
    triple is sufficient for moving its entire graph. -/
theorem particle_cyclic_move (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S') (cl : TableAction L R')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (ha : H' x a) (hb : H' y b) (hc : H' z c)
    (ia : I' y a) (ib : I' z b) (ic : I' x c) : SectionMove R' H' I' := by
  obtain ⟨J',pj,pull⟩ := particle_space_pull (particle_power_space w kc lp r) ck cl pi
  obtain ⟨l,m,n⟩ := particle_cyclic_rotation w kc lp two three neg ck dk back xy xz pi pull
  have eq := unique H' J' a b c ph pj ha hb hc ((l a).mpr ia) ((m b).mpr ib) ((n c).mpr ic)
  intro u v uv d
  exact (eq u d).trans (pull u v d uv)


/-- Construct the other two responses by moving the first one.
    Equality after the third step is proved at every input. -/
theorem particle_cyclic_rotate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S') (cl : TableAction L R')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (pu : PowerSpace Q e o K r U') (ux : U' x e) (uy : U' y o) (uz : U' z o) :
    ∃ V' W', PowerSpace Q e o K r V' ∧ PowerSpace Q e o K r W' ∧
      V' x o ∧ V' y e ∧ V' z o ∧ W' x o ∧ W' y o ∧ W' z e ∧
      SectionMove R' U' V' ∧ SectionMove R' V' W' ∧ SectionMove R' W' U' := by
  have space := particle_power_space w kc lp r
  obtain ⟨W',pw,pull⟩ := particle_space_pull space ck cl pu
  obtain ⟨l,m,n⟩ := particle_cyclic_rotation w kc lp two three neg ck dk back xy xz pu pull
  have wx := (l o).mpr uy
  have wy := (m o).mpr uz
  have wz := (n e).mpr ux
  obtain ⟨V',pv,next⟩ := particle_space_pull space ck cl pw
  obtain ⟨a,b,c⟩ := particle_cyclic_rotation w kc lp two three neg ck dk back xy xz pw next
  have vx := (a o).mpr wy
  have vy := (b e).mpr wz
  have vz := (c o).mpr wx
  exact ⟨V',W',pv,pw,vx,vy,vz,wx,wy,wz,
    particle_cyclic_move w kc lp two three neg ck dk cl back xy xz unique pu pv ux uy uz vy vz vx,
    fun {_ _} uv d => next _ _ d uv,fun {_ _} uv d => pull _ _ d uv⟩


/-- A quadratic is fixed by the motion precisely when the three probe
    values agree. -/
theorem particle_cyclic_fixed (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S') (cl : TableAction L R')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (ph : PowerSpace Q e o K r H') :
    SectionMove R' H' H' ↔ ∃ a, H' x a ∧ H' y a ∧ H' z a := by
  constructor
  · intro same
    obtain ⟨a,ha⟩ := (particle_span w kc two three ph.1 x).1
    have zx := (particle_factor_inverse w kc lp ck dk back z x).mpr xz
    exact ⟨a,ha,(same xy a).mp ha,(same zx a).mpr ha⟩
  rintro ⟨a,hx,hy,hz⟩
  exact particle_cyclic_move w kc lp two three neg ck dk cl back xy xz unique ph ph hx hy hz hy hz hx

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCyclicFixed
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

/-- A single measured cycle preserves exactly the multiples of the
    mixed product. This includes the zero multiple. -/
theorem particle_cyclic_invariant (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S') (cl : TableAction L R')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (pb : PowerSpace Q e o K r B') (bx : B' x e) (by' : B' y e) (bz : B' z e) :
    ∀ H', PowerSpace Q e o K r H' →
      (SectionMove R' H' H' ↔ ∃ a, Aligned Q e a ∧ Equivalent H' (SectionScale Q e o a B')) := by
  intro H' ph
  have fixed := particle_cyclic_fixed w kc lp two three neg ck dk cl back xy xz unique ph
  have atUnit : ∀ a v, Aligned Q e a → B' v e → SectionScale Q e o a B' v a :=
    fun _ _ ra one => ⟨e,one,am_one_right w ra⟩
  constructor
  · intro stable
    obtain ⟨a,hx,hy,hz⟩ := fixed.mp stable
    have ra := particle_section_aligned w kc ph.1 hx
    have pa := (particle_power_space w kc lp r).2.1.1 a _ ra pb
    exact ⟨a,ra,unique _ _ a a a ph pa hx hy hz
      (atUnit a x ra bx) (atUnit a y ra by') (atUnit a z ra bz)⟩
  rintro ⟨a,ra,eq⟩
  exact fixed.mpr ⟨a,(eq x a).mpr (atUnit a x ra bx),(eq y a).mpr (atUnit a y ra by'),
    (eq z a).mpr (atUnit a z ra bz)⟩


/-- A zero with neighboring values adding to the unit rules out any
    scalar trace response, regardless of the proposed census. -/
theorem particle_cyclic_obstruction (w : rw_marked Q e o f M D₀ P)
    (xy : R' x y) (xz : S' x z) (hx : H' x o) (hy : H' y a) (hz : H' z b)
    (ab : IntrinsicSum Q a b e) : ¬ ∃ q, CensusGain Q e o K R' S' H' q := by
  rintro ⟨_,_,_,_,_,⟨_,gain⟩,_⟩
  have oe := gain x y z o a b e xy xz hx hy hz ab
  exact am_one_live w (am_congr w oe (am_zero_right w (ad_axis w oe)) am_refl am_refl)


/-- The cyclic basis cannot be assigned the individual census gains
    of the two squares and their mixed product. -/
theorem particle_cyclic_exclude (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (pu : PowerSpace Q e o K r U') (ux : U' x e) (uy : U' y o) (uz : U' z o)
    (vx : V' x o) (vy : V' y e) (vz : V' z o) (wx : W' x o) (wy : W' y o) (wz : W' z e) :
    (¬ ∃ q, CensusGain Q e o K R' S' U' q) ∧
      (¬ ∃ q, CensusGain Q e o K R' S' V' q) ∧
      (¬ ∃ q, CensusGain Q e o K R' S' W' q) := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w) e
  obtain ⟨u,yu⟩ := ck.total y
  have yx := (particle_factor_inverse w kc lp ck dk back x y).mp xy
  have uu := (particle_cyclic_step w kc lp two three neg ck dk back xy xz pu u yu o).mpr uz
  exact ⟨particle_cyclic_obstruction w yu yx uy uu ux zero.1,
    particle_cyclic_obstruction w xy xz vx vy vz zero.2,
    particle_cyclic_obstruction w xy xz wx wy wz zero.1⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCyclicBasis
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

/-- A motion acting by the same gain on every quadratic cannot
    carry any zero of a quadratic to a unit reading. -/
theorem particle_cyclic_descent (w : rw_marked Q e o f M D₀ P)
    (no : ∀ T', TableAction K T' → PreservesDiagonal Q e o t K T' →
      ∃ q, ∀ H', PowerSpace Q e o K r H' → MotionGain Q e o T' H' q)
    (ck : TableAction K R') (xy : R' x y)
    (ph : PowerSpace Q e o K r H') (hx : H' x o) (hy : H' y e) :
    ¬ PreservesDiagonal Q e o t K R' := by
  intro pass
  obtain ⟨q,gain⟩ := no R' ck pass
  have oe := gain H' ph x y o e xy hx hy
  exact am_one_live w (am_congr w oe (am_zero_right w (ad_axis w oe)) am_refl am_refl)


/-- The three quadratics are forced by the three unit tests.
    The same cycle transports their tables at every first weight. -/
theorem particle_cyclic_basis (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (mm : am_mul Q e o m m n) (nn : am_mul Q e o n n m) (prod : am_mul Q e o m n e) (td : am_mul Q e o t d e)
    (row : BlockTwo Q e o f x e e e o) (left : BlockTwo Q e o f y m e n o)
    (right : BlockTwo Q e o f z n e m o)
    (ck : TableAction K R') (dk : TableAction K S') (cl : TableAction L R')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (pb : PowerSpace Q e o K r B') (bx : B' x e) (by' : B' y e) (bz : B' z e)
    (no : ∀ T', TableAction K T' → PreservesDiagonal Q e o t K T' →
      ∃ q, ∀ H', PowerSpace Q e o K r H' → MotionGain Q e o T' H' q) :
    (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      ∃ H', PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
        ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J') ∧
    (∀ H', PowerSpace Q e o K r H' →
      (SectionMove R' H' H' ↔ ∃ a, Aligned Q e a ∧ Equivalent H' (SectionScale Q e o a B'))) ∧
    (∃ U' V' W', PowerSpace Q e o K r U' ∧ PowerSpace Q e o K r V' ∧ PowerSpace Q e o K r W' ∧
      U' x e ∧ U' y o ∧ U' z o ∧ V' x o ∧ V' y e ∧ V' z o ∧ W' x o ∧ W' y o ∧ W' z e ∧
      PlaneFit Q e o U' (BlockTwo Q e o f) d d d o ∧
      SectionMove R' U' V' ∧ SectionMove R' V' W' ∧ SectionMove R' W' U' ∧
      (¬ ∃ a, SectionRatio Q e o U' V' a) ∧ (¬ ∃ a, SectionRatio Q e o V' W' a) ∧
      (¬ ∃ a, SectionRatio Q e o W' U' a) ∧
      (¬ ∃ q, CensusGain Q e o K R' S' U' q) ∧
      (¬ ∃ q, CensusGain Q e o K R' S' V' q) ∧
      (¬ ∃ q, CensusGain Q e o K R' S' W' q) ∧
      Equivalent (SectionAdd Q U' (SectionAdd Q V' W')) B' ∧
      (∀ F' u v, R' u v → ∀ h j,
        (OuterReading Q e o F' U' h u j ↔ OuterReading Q e o F' V' h v j) ∧
        (OuterReading Q e o F' V' h u j ↔ OuterReading Q e o F' W' h v j) ∧
        (OuterReading Q e o F' W' h u j ↔ OuterReading Q e o F' U' h v j)) ∧
      (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        let H' := SectionAdd Q (SectionScale Q e o a U')
          (SectionAdd Q (SectionScale Q e o b V') (SectionScale Q e o c W'))
        PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
        ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J')) ∧
    ¬ PreservesDiagonal Q e o t K R' ∧ ¬ PreservesDiagonal Q e o t K S' := by
  have rd := ad_axis w (am_reverse w td)
  have unique := particle_cyclic_unique w kc two three neg mn mm nn prod td row left right
  obtain ⟨U',pu,fit,ux,uy,uz⟩ := particle_cyclic_seed w kc two three neg mn td rd row left right
  obtain ⟨V',W',pv,pw,vx,vy,vz,wx,wy,wz,uv,vw,wu⟩ :=
    particle_cyclic_rotate w kc lp two three neg ck dk cl back xy xz unique pu ux uy uz
  have synth := particle_cyclic_synthesis w kc lp unique pu pv pw ux uy uz vx vy vz wx wy wz
  have sum := particle_cyclic_total w kc lp unique pu pv pw ux uy uz vx vy vz wx wy wz pb bx by' bz
  obtain ⟨nu,nv,nw⟩ := particle_cyclic_exclude w kc lp two three neg ck dk back xy xz pu
    ux uy uz vx vy vz wx wy wz
  refine ⟨?_,particle_cyclic_invariant w kc lp two three neg ck dk cl back xy xz unique pb bx by' bz,
    ⟨U',V',W',pu,pv,pw,ux,uy,uz,vx,vy,vz,wx,wy,wz,fit,uv,vw,wu,
      particle_cyclic_apart w uy vy,particle_cyclic_apart w vz wz,particle_cyclic_apart w wx ux,
      nu,nv,nw,sum,?_,synth⟩,
    particle_cyclic_descent w no ck xy pv vx vy,
    particle_cyclic_descent w no dk xz pw wx wz⟩
  · intro a b c ra rb rc
    exact ⟨_,synth a b c ra rb rc⟩
  intro F' u v move h j
  exact ⟨particle_cyclic_outer uv u v move h j,particle_cyclic_outer vw u v move h j,
    particle_cyclic_outer wu u v move h j⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCyclicMean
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

/-- Compare three copies of a proposed reading with the total
    of the three measured values. -/
def CyclicMean (Q : X → X → Prop) (e o t x y z : X) (H' : X → X → Prop) (a : X) : Prop :=
  ∃ i j k u v, H' x i ∧ H' y j ∧ H' z k ∧ IntrinsicSum Q j k u ∧
    IntrinsicSum Q i u v ∧ am_mul Q e o t a v


/-- Every quadratic gives one mean row. The measured cycle preserves
    it, the common unit measures one, and both section operations
    commute with taking the mean. -/
theorem particle_cyclic_mean (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z) :
    (∀ H', PowerSpace Q e o K r H' → ∃ a, Aligned Q e a ∧
      ∀ b, CyclicMean Q e o t x y z H' b ↔ SameRow Q b a) ∧
    (∀ H' I', PowerSpace Q e o K r I' → SectionMove R' H' I' →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ CyclicMean Q e o t x y z I' a) ∧
    (∀ H' : X → X → Prop, H' x e → H' y e → H' z e → CyclicMean Q e o t x y z H' e) ∧
    (∀ H' a s b, CyclicMean Q e o t x y z H' a → am_mul Q e o s a b →
      CyclicMean Q e o t x y z (SectionScale Q e o s H') b) ∧
    (∀ H' I' a b c, CyclicMean Q e o t x y z H' a → CyclicMean Q e o t x y z I' b →
      IntrinsicSum Q a b c → CyclicMean Q e o t x y z (SectionAdd Q H' I') c) := by
  have law := an_group w
  have add := law.reversible.toProbeSum.total
  have cr := rc_succ (count_one w) two
  have nt := roc_live w cr three
  have rt := am_star_axis w (rc_self w (rc_succ cr three))
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro H' ph
    obtain ⟨i,hi⟩ := (particle_span w kc two three ph.1 x).1
    obtain ⟨j,hj⟩ := (particle_span w kc two three ph.1 y).1
    obtain ⟨k,hk⟩ := (particle_span w kc two three ph.1 z).1
    obtain ⟨u,jk⟩ := add j k
    obtain ⟨v,iu⟩ := add i u
    have ru := an_sum_axis w (particle_section_aligned w kc ph.1 hj)
      (particle_section_aligned w kc ph.1 hk) jk
    have rv := an_sum_axis w (particle_section_aligned w kc ph.1 hi) ru iu
    obtain ⟨d,rd,_,_,td,_⟩ := am_inverse w rt nt
    obtain ⟨a,dv,_⟩ := am_total w rd v
    obtain ⟨_,ta,_⟩ := am_total w rt a
    have av := am_move w ta am_refl am_refl
      (am_congr w (am_compose w td dv ta) am_one_left am_refl am_refl)
    refine ⟨a,am_closed w dv rv,?_⟩
    intro b
    constructor
    · rintro ⟨_,_,_,_,_,hi',hj',hk',jk',iu',tb⟩
      have ii := particle_section_single w kc two three ph.1 hi' hi
      have jj := particle_section_single w kc two three ph.1 hj' hj
      have kk := particle_section_single w kc two three ph.1 hk' hk
      have uu := law.single ((ag_rows w jj kk am_refl).mp jk') jk
      exact (am_cancel w nt tb av).mpr (law.single ((ag_rows w ii uu am_refl).mp iu') iu)
    intro ba
    exact ⟨i,j,k,u,v,hi,hj,hk,jk,iu,am_move w av am_refl (am_rev ba) am_refl⟩
  · intro H' I' pi move a
    obtain ⟨left,mid,right⟩ := particle_cyclic_rotation w kc lp two three neg ck dk back xy xz pi
      (I':=H') (fun _ _ b edge => move edge b)
    constructor
    · rintro ⟨i,j,k,_,v,hi,hj,hk,jk,iu,ta⟩
      obtain ⟨p,ij⟩ := add i j
      exact ⟨k,i,j,p,v,(right k).mp hk,(left i).mp hi,(mid j).mp hj,
        ij,an_swap w (defect_assoc w ij jk iu),ta⟩
    rintro ⟨i,j,k,_,v,hi,hj,hk,jk,iu,ta⟩
    obtain ⟨p,ki⟩ := add k i
    exact ⟨j,k,i,p,v,(left j).mpr hj,(mid k).mpr hk,(right i).mpr hi,
      ki,az_rotate w jk ki (an_swap w iu),ta⟩
  · intro H' hx hy hz
    exact ⟨e,e,e,r,t,hx,hy,hz,two,an_swap w three,am_one_right w rt⟩
  · rintro H' a s b ⟨i,j,k,u,v,hi,hj,hk,jk,iu,ta⟩ sa
    have rs := ad_axis w sa
    obtain ⟨_,si,_⟩ := am_total w rs i
    obtain ⟨_,sj,_⟩ := am_total w rs j
    obtain ⟨_,sk,_⟩ := am_total w rs k
    obtain ⟨_,su,_⟩ := am_total w rs u
    obtain ⟨_,sv,_⟩ := am_total w rs v
    exact ⟨_,_,_,_,_,⟨i,hi,si⟩,⟨j,hj,sj⟩,⟨k,hk,sk⟩,ag_distrib w jk sj sk su,
      ag_distrib w iu si su sv,raq_cross w sa ta sv⟩
  rintro H' I' a b c ⟨i,j,k,u,_,hi,hj,hk,jk,iu,ta⟩ ⟨l,m,n,p,_,il,im,in',mn,lp',tb⟩ ab
  obtain ⟨_,isum⟩ := add i l
  obtain ⟨_,jsum⟩ := add j m
  obtain ⟨_,ksum⟩ := add k n
  obtain ⟨_,usum⟩ := add u p
  obtain ⟨_,tc,_⟩ := am_total w rt c
  exact ⟨_,_,_,_,_,⟨i,l,hi,il,isum⟩,⟨j,m,hj,im,jsum⟩,⟨k,n,hk,in',ksum⟩,
    raq_medial w jk mn jsum ksum usum,raq_medial w iu lp' isum usum (ag_distrib w ab ta tb tc),tc⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCyclicNecessary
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

/-- Add the three translates before comparing invariant scalar values.
    Only single valuedness, scaling, addition, and invariance under
    the one measured motion are used. Normalization is at the mixed product. -/
theorem particle_cyclic_necessary (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S') (cl : TableAction L R')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (pb : PowerSpace Q e o K r B') (bx : B' x e) (by' : B' y e) (bz : B' z e) :
    ∀ F : (X → X → Prop) → X → Prop,
      F B' e →
      (∀ H' a b, PowerSpace Q e o K r H' → F H' a → F H' b → SameRow Q a b) →
      (∀ H' s a b, PowerSpace Q e o K r H' → am_mul Q e o s a b →
        F H' a → F (SectionScale Q e o s H') b) →
      (∀ H' I' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
        F H' a → F I' b → IntrinsicSum Q a b c → F (SectionAdd Q H' I') c) →
      (∀ H' I' a, PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
        SectionMove R' H' I' → F H' a → F I' a) →
      ∀ H' a, PowerSpace Q e o K r H' → F H' a → CyclicMean Q e o t x y z H' a := by
  intro F unit single scale add move H' a ph ha
  obtain ⟨i,hi⟩ := (particle_span w kc two three ph.1 x).1
  obtain ⟨j,hj⟩ := (particle_span w kc two three ph.1 y).1
  obtain ⟨k,hk⟩ := (particle_span w kc two three ph.1 z).1
  have space := particle_power_space w kc lp r
  obtain ⟨I',pi,pull⟩ := particle_space_pull space ck cl ph
  obtain ⟨J',pj,next⟩ := particle_space_pull space ck cl pi
  obtain ⟨ix,iy,iz⟩ := particle_cyclic_rotation w kc lp two three neg ck dk back xy xz ph pull
  obtain ⟨jx,jy,jz⟩ := particle_cyclic_rotation w kc lp two three neg ck dk back xy xz pi next
  have ij := (ix j).mpr hj
  have ik := (iy k).mpr hk
  have ii := (iz i).mpr hi
  have jk := (jx k).mpr ik
  have ji := (jy i).mpr ii
  have jj := (jz j).mpr ij
  have hj' : SectionMove R' H' J' := particle_cyclic_move w kc lp two three neg ck dk cl back xy xz unique ph pj hi hj hk ji jj jk
  have fj := move H' J' a ph pj hj' ha
  have fi := move J' I' a pj pi (fun {_ _} uv c => next _ _ c uv) fj
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,ku⟩ := plus j k
  obtain ⟨v,iv⟩ := plus i u
  obtain ⟨p,ki⟩ := plus k i
  have jp := az_rotate w ku ki (an_swap w iv)
  obtain ⟨q,iq⟩ := plus i j
  have kq := az_rotate w ki iq (an_swap w jp)
  have aligned := fun {h b} (hit : H' h b) => particle_section_aligned w kc ph.1 hit
  have rv := an_sum_axis w (aligned hi) (an_sum_axis w (aligned hj) (aligned hk) ku) iv
  have mul := space.2.1.1 v _ rv pb
  have sum := space.2.1.2 _ _ pi pj
  have all := space.2.1.2 _ _ ph sum
  have act : SectionMove R' (SectionAdd Q H' (SectionAdd Q I' J')) (SectionScale Q e o v B') :=
    particle_cyclic_move w kc lp two three neg ck dk cl back xy xz unique all mul
      (a:=v) (b:=v) (c:=v)
    ⟨i,u,hi,⟨j,k,ij,jk,ku⟩,iv⟩ ⟨j,p,hj,⟨k,i,ik,ji,ki⟩,jp⟩ ⟨k,q,hk,⟨i,j,ii,jj,iq⟩,kq⟩
    ⟨e,by',am_one_right w rv⟩ ⟨e,bz,am_one_right w rv⟩ ⟨e,bx,am_one_right w rv⟩
  have rr := an_sum_axis w am_unit am_unit two
  obtain ⟨b,ra,_⟩ := am_total w rr a
  obtain ⟨c,ta,_⟩ := am_total w (an_sum_axis w rr am_unit three) a
  have aa := ad_right w (an_group w) two am_one_left am_one_left ra
  have ab := ad_right w (an_group w) (an_swap w three) am_one_left ra ta
  have value := add _ _ _ _ _ ph sum ha (add _ _ _ _ _ pi pj fi fj aa) ab
  have cv := single _ c v mul (move _ _ c all mul act value) (scale _ _ _ _ pb (am_one_right w rv) unit)
  exact ⟨i,j,k,u,v,hi,hj,hk,ku,iv,am_move w ta am_refl am_refl cv⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCyclicScalar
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

/-- A shared scalar quarter-turn negates every quadratic section.
    For a single-valued assignment invariant under shared motions,
    compatibility with scaling forces each assigned value to vanish.
    Neither additivity nor existence of a value is needed. -/
theorem particle_cyclic_scalar (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) :
    ∀ F : (X → X → Prop) → X → Prop,
      (∀ H' a b, PowerSpace Q e o K r H' → F H' a → F H' b → SameRow Q a b) →
      (∀ H' s a b, PowerSpace Q e o K r H' → am_mul Q e o s a b → F H' a →
        F (SectionScale Q e o s H') b) →
      (∀ T' H' J' a, TableAction K T' → TableAction L T' →
        PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
        SectionMove T' H' J' → F H' a → F J' a) →
      ∀ H' a, PowerSpace Q e o K r H' → F H' a → SameRow Q a o := by
  intro F single scale keep H' a ph hit
  obtain ⟨t,three⟩ := (an_group w).reversible.toProbeSum.total r e
  obtain ⟨i,turn⟩ := turn_exists w
  have ri := turn_axis w turn
  obtain ⟨j,_,star,_⟩ := am_star_total w ri
  have self : Equivalent (am_mul Q e o i) (am_mul Q e o i) := fun _ _ => Iff.rfl
  have ck := (hs_phase_central w kc lp star (turn_star w turn star).2 self).1
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  have cl := (hs_same_group sol _).2.mp ck
  obtain ⟨g,neg,ii⟩ := turn
  have gain := particle_joint_scalar_gain w kc two three self ph (rpow_succ (rpow_one w ri) two ii)
  have move : SectionMove (am_mul Q e o i) (SectionScale Q e o g H') H' := by
    intro x y xy c
    constructor
    · rintro ⟨d,hd,dc⟩
      obtain ⟨v,hv⟩ := (particle_span w kc two three ph.1 y).1
      exact particle_section_rows w kc ph.1 hv
        (am_congr w (gain x y d v xy hd hv) dc am_refl am_refl)
    intro hc
    obtain ⟨d,hd⟩ := (particle_span w kc two three ph.1 x).1
    exact ⟨d,hd,gain x y d c xy hd hc⟩
  have rg := ad_axis w (sign_unit w neg)
  have scaled := (particle_power_space w kc lp r).2.1.1 g H' rg ph
  obtain ⟨b,ga,_⟩ := am_total w rg a
  have other := keep _ _ _ b ck cl scaled ph move (scale H' g a b ph ga hit)
  exact (an_fixed w ((an_left w neg).mp ga)).mp (single H' a b ph hit other)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCyclicChoose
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

/-- The comparison uses no probe points or averaging formula. Test
    single-valued row readings on all quadratics for linearity, transport
    and agreement with the existing unit on the invariant product. -/
def CycleReading (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) (r : X) (R' B' : X → X → Prop)
    (F : (X → X → Prop) → X → Prop) : Prop :=
  F B' e ∧
  (∀ H', PowerSpace Q e o K r H' → ∃ a, Aligned Q e a ∧ ∀ b, F H' b ↔ SameRow Q b a) ∧
  (∀ H' s a b, PowerSpace Q e o K r H' → am_mul Q e o s a b →
    F H' a → F (SectionScale Q e o s H') b) ∧
  (∀ H' I' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
    F H' a → F I' b → IntrinsicSum Q a b c → F (SectionAdd Q H' I') c) ∧
  ∀ H' I' a, PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
    SectionMove R' H' I' → F H' a → F I' a


/-- The cycle selects the mean under the stated tests. Enlarging
    invariance to every shared motion is incompatible with the unit. -/
theorem particle_cyclic_choose (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S') (cl : TableAction L R')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (pb : PowerSpace Q e o K r B') (bx : B' x e) (by' : B' y e) (bz : B' z e) :
    CycleReading Q e o K r R' B' (CyclicMean Q e o t x y z) ∧
    (∀ F, CycleReading Q e o K r R' B' F →
      (∀ H' a, PowerSpace Q e o K r H' → (F H' a ↔ CyclicMean Q e o t x y z H' a)) ∧
      ¬ (∀ T' H' I' a, TableAction K T' → TableAction L T' →
        PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
        SectionMove T' H' I' → F H' a → F I' a)) := by
  obtain ⟨total,stable,unit,scale,add⟩ := particle_cyclic_mean w kc lp two three neg ck dk back xy xz
  refine ⟨⟨unit B' bx by' bz,total,fun _ _ _ _ _ ab h => scale _ _ _ _ h ab,
    fun _ _ _ _ _ _ _ => add _ _ _ _ _,fun _ _ _ _ pi act => (stable _ _ pi act _).mp⟩,?_⟩
  rintro F ⟨one,dom,mul,plus,keep⟩
  have single : ∀ H' a b, PowerSpace Q e o K r H' → F H' a → F H' b → SameRow Q a b := by
    intro H' a b ph ha hb
    obtain ⟨c,_,eq⟩ := dom H' ph
    exact am_trans ((eq a).mp ha) (am_rev ((eq b).mp hb))
  have need := particle_cyclic_necessary w kc lp two three neg ck dk cl back xy xz unique pb bx by' bz
    F one single mul plus keep
  refine ⟨?_,fun all => am_one_live w (particle_cyclic_scalar w kc lp two F single mul all B' e pb one)⟩
  intro H' a ph
  obtain ⟨b,_,rep⟩ := dom H' ph
  obtain ⟨c,_,row⟩ := total H' ph
  have bc := (row b).mp (need _ _ ph ((rep b).mpr am_refl))
  exact ⟨need _ _ ph,fun h => (rep a).mpr (am_trans ((row a).mp h) (am_rev bc))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCyclicMixed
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

/-- The scalar obtained by the orbit comparison equals the mixed
    coefficient in every fitted quadratic. -/
theorem particle_cyclic_mixed (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (row : BlockTwo Q e o f x e e e o) (left : BlockTwo Q e o f y m e n o)
    (right : BlockTwo Q e o f z n e m o)
    (total : ∀ H', PowerSpace Q e o K r H' → ∃ a, Aligned Q e a ∧
      ∀ b, CyclicMean Q e o t x y z H' b ↔ SameRow Q b a) :
    ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j := by
  intro H' i j k ph ri rj rk fit a
  obtain ⟨A,hx,l⟩ := fit x e e e o row
  obtain ⟨B,hy,p⟩ := fit y m e n o left
  obtain ⟨C,hz,q⟩ := fit z n e m o right
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,bc⟩ := add B C
  obtain ⟨v,av⟩ := add A u
  have tj := particle_cyclic_sum w two three neg mn ri rj rk l p q bc av
  obtain ⟨b,_,rep⟩ := total H' ph
  have jb := (rep j).mp ⟨A,B,C,u,v,hx,hy,hz,bc,av,tj⟩
  exact ⟨fun hit => am_trans ((rep a).mp hit) (am_rev jb),fun aj => (rep a).mpr (am_trans aj jb)⟩


/-- A unit at any one of the three positions has the same mean. -/
theorem particle_cyclic_values (w : rw_marked Q e o f M D₀ P)
    (td : am_mul Q e o t d e)
    (ux : U' x e) (uy : U' y o) (uz : U' z o) (vx : V' x o) (vy : V' y e) (vz : V' z o)
    (wx : W' x o) (wy : W' y o) (wz : W' z e) :
    CyclicMean Q e o t x y z U' d ∧ CyclicMean Q e o t x y z V' d ∧
      CyclicMean Q e o t x y z W' d := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨⟨e,o,o,o,e,ux,uy,uz,(zero o).1,(zero e).2,td⟩,
    ⟨o,e,o,e,e,vx,vy,vz,(zero e).2,(zero e).1,td⟩,
    ⟨o,o,e,e,e,wx,wy,wz,(zero e).1,(zero e).1,td⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCyclicGroup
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

/-- Both comparisons use the same positions, unit and mixed product. -/
theorem particle_cyclic_group (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (mm : am_mul Q e o m m n) (nn : am_mul Q e o n n m) (prod : am_mul Q e o m n e) (td : am_mul Q e o t d e)
    (row : BlockTwo Q e o f x e e e o) (left : BlockTwo Q e o f y m e n o)
    (right : BlockTwo Q e o f z n e m o)
    (ck : TableAction K R') (dk : TableAction K S') (cl : TableAction L R')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (pb : PowerSpace Q e o K r B') (bx : B' x e) (by' : B' y e) (bz : B' z e)
    (no : ∀ T', TableAction K T' → PreservesDiagonal Q e o t K T' →
      ∃ q, ∀ H', PowerSpace Q e o K r H' → MotionGain Q e o T' H' q) :
    CycleReading Q e o K r R' B' (CyclicMean Q e o t x y z) ∧
    (∀ F, CycleReading Q e o K r R' B' F →
      (∀ H' a, PowerSpace Q e o K r H' → (F H' a ↔ CyclicMean Q e o t x y z H' a)) ∧
      ¬ (∀ T' H' I' a, TableAction K T' → TableAction L T' →
        PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
        SectionMove T' H' I' → F H' a → F I' a)) ∧
    (∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j) ∧
    (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      ∃ H', PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
        ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J') ∧
    (∀ H', PowerSpace Q e o K r H' →
      (SectionMove R' H' H' ↔ ∃ a, Aligned Q e a ∧ Equivalent H' (SectionScale Q e o a B'))) ∧
    (∃ U' V' W', PowerSpace Q e o K r U' ∧ PowerSpace Q e o K r V' ∧ PowerSpace Q e o K r W' ∧
      U' x e ∧ U' y o ∧ U' z o ∧ V' x o ∧ V' y e ∧ V' z o ∧ W' x o ∧ W' y o ∧ W' z e ∧
      CyclicMean Q e o t x y z U' d ∧ CyclicMean Q e o t x y z V' d ∧
      CyclicMean Q e o t x y z W' d ∧
      PlaneFit Q e o U' (BlockTwo Q e o f) d d d o ∧
      SectionMove R' U' V' ∧ SectionMove R' V' W' ∧ SectionMove R' W' U' ∧
      (¬ ∃ a, SectionRatio Q e o U' V' a) ∧ (¬ ∃ a, SectionRatio Q e o V' W' a) ∧
      (¬ ∃ a, SectionRatio Q e o W' U' a) ∧
      (¬ ∃ q, CensusGain Q e o K R' S' U' q) ∧
      (¬ ∃ q, CensusGain Q e o K R' S' V' q) ∧
      (¬ ∃ q, CensusGain Q e o K R' S' W' q) ∧
      Equivalent (SectionAdd Q U' (SectionAdd Q V' W')) B' ∧
      (∀ F' u v, R' u v → ∀ h j,
        (OuterReading Q e o F' U' h u j ↔ OuterReading Q e o F' V' h v j) ∧
        (OuterReading Q e o F' V' h u j ↔ OuterReading Q e o F' W' h v j) ∧
        (OuterReading Q e o F' W' h u j ↔ OuterReading Q e o F' U' h v j)) ∧
      (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        let H' := SectionAdd Q (SectionScale Q e o a U')
          (SectionAdd Q (SectionScale Q e o b V') (SectionScale Q e o c W'))
        PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
        ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J')) ∧
    ¬ PreservesDiagonal Q e o t K R' ∧ ¬ PreservesDiagonal Q e o t K S' := by
  have unique := particle_cyclic_unique w kc two three neg mn mm nn prod td row left right
  obtain ⟨test,forced⟩ := particle_cyclic_choose w kc lp two three neg ck dk cl back xy xz unique pb bx by' bz
  have mixed := particle_cyclic_mixed w two three neg mn row left right test.2.1
  obtain ⟨iso,fixed,⟨U',V',W',pu,pv,pw,ux,uy,uz,vx,vy,vz,wx,wy,wz,rest⟩,fail⟩ :=
    particle_cyclic_basis w kc lp two three neg mn mm nn prod td row left right ck dk cl back xy xz pb bx by' bz no
  obtain ⟨cu,cv,cw⟩ := particle_cyclic_values w td ux uy uz vx vy vz wx wy wz
  exact ⟨test,forced,mixed,iso,fixed,
    ⟨U',V',W',pu,pv,pw,ux,uy,uz,vx,vy,vz,wx,wy,wz,cu,cv,cw,rest⟩,fail⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCyclicPoints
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

/-- The common unit reading and its two images give three quadratic
    probes. Both images keep the mixed product equal to the unit and
    exchange the two squared readings. -/
theorem particle_cyclic_points (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (fx : F' x e) (gx : G' x e)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (ph : SixthPair Q e o a b) (xy : R' x y) (xz : S' x z) :
    BlockTwo Q e o f x e e e o ∧ BlockTwo Q e o f y m e n o ∧ BlockTwo Q e o f z n e m o := by
  have move : ∀ {H' T' : X → X → Prop} {p i}, PowerSpace Q e o K e H' →
      H' x e → MotionGain Q e o T' H' i → T' x p → H' p i := by
    intro H' T' p i power hx gain xp
    obtain ⟨j,hp⟩ := (particle_span w kc two three power.1 p).1
    have ij := gain x p e j xp hx hp
    exact particle_section_rows w kc power.1 hp
      (am_congr w ij (am_one_right w (ad_axis w ij)) am_refl am_refl)
  have block : ∀ {p i j u v}, F' p i → G' p j → am_mul Q e o i i u →
      am_mul Q e o i j e → am_mul Q e o j j v → BlockTwo Q e o f p u e v o := by
    intro p i j u v fi gj ii ij jj
    obtain ⟨c,d,rc,_,_,df,sum⟩ := particle_frame_at w p
    obtain ⟨pc,pd⟩ := ap_coordinates w sum df rc
    have ci := ap_unique w pc ((first p i).mp fi)
    have dj := ap_unique w pd ((second p j).mp gj)
    have ri := ad_axis w ii
    have rj := ad_axis w jj
    obtain ⟨_,iu,_⟩ := am_total w ri u
    obtain ⟨_,ju,_⟩ := am_total w rj u
    obtain ⟨_,iv,_⟩ := am_total w ri v
    obtain ⟨_,jv,_⟩ := am_total w rj v
    exact ⟨i,j,_,_,_,_,⟨ri,rj,_,am_move w df dj am_refl am_refl,
      (ag_rows w ci am_refl am_refl).mp sum⟩,⟨ii,ij,jj,iu,ju,iv,jv⟩,am_refl⟩
  exact ⟨block fx gx am_one_left am_one_left am_one_left,
    block (move pf fx fr xy) (move pg gx gr xy) aa ph.2.2 bb,
    block (move pf fx fs xz) (move pg gx gs xz) bb (sixth_reverse w ph).2.2 aa⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCyclicFrame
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

/-- Derive the orbit and both first-weight families using one and
    the same frame, critical pair and measured product. -/
theorem particle_cyclic_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (tp : am_mul Q e o t p r) (tl : am_mul Q e o t l g)
    (rl : Aligned Q e l) (gap : IntrinsicSum Q e l p)
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n)
    (td : am_mul Q e o t d e) (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (mn : IntrinsicSum Q m n g) (mm : am_mul Q e o m m n) (nn : am_mul Q e o n n m)
    (prod : am_mul Q e o m n e) (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) (diff : ¬ SameRow Q m n) :
    ∃ x y z F' G' A' B' R' S',
      PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
      (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
      (PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e) ∧
      (PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e) ∧
      PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧
      SplitMotion Q K B' R' ∧ SplitMotion Q K B' S' ∧ TableAction L R' ∧ TableAction L S' ∧
      (∀ T', SplitMotion Q K B' T' → Equivalent T' R' ∨ Equivalent T' S') ∧
      R' x y ∧ S' x z ∧ (∀ u v, R' u v ↔ S' v u) ∧
      MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
      MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a ∧
      BlockTwo Q e o f x e e e o ∧ BlockTwo Q e o f y m e n o ∧ BlockTwo Q e o f z n e m o ∧
      (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
      (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l) ∧
      (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
      (∃ Φ, ProductReading Q e o K L Φ ∧
          (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
        (∀ Φ, ProductReading Q e o K L Φ →
          (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
          (∀ z, Φ e o z ↔ SameRow Q z l) ∧ (∀ z, Φ e e z ↔ SameRow Q z p) ∧
          (∀ z, Φ t e z ↔ SameRow Q z o) ∧ (∀ z, Φ t r z ↔ SameRow Q z e)) ∧
      (∀ Φ Ψ, AreaProduct Q e o f Φ F' → AreaProduct Q e o f Ψ G' →
        ∀ T', (TableAction K T' ∧ JointGain Q e o T' Φ e ∧ JointGain Q e o T' Ψ e) ↔
          (TableAction K T' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove T' H' H')) ∧
      (∀ T', (TableAction K T' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove T' H' H') ↔
        Equivalent T' (am_mul Q e o e) ∨ Equivalent T' (am_mul Q e o m) ∨
          Equivalent T' (am_mul Q e o n)) ∧
      (∀ Φ, Coupling Q e o t K Φ ↔
          (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
          (∀ x, PowerSpace Q e o K r (Φ x))) ∧
      let resolution := fun (i : X) (F' : X → X → Prop) =>
        let reads := fun Φ : X → X → X → Prop => Coupling Q e o t K Φ ∧
          ∀ y, AxisWeight Q e o K L i (fun v z => Φ v y z)
        (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
          ∃ Φ, reads Φ ∧ Φ x x a ∧ Φ x y b ∧ Φ x z c ∧
            ∀ Ψ, reads Ψ → Ψ x x a → Ψ x y b → Ψ x z c → ∀ u, Equivalent (Φ u) (Ψ u)) ∧
        (∀ H', PowerSpace Q e o K r H' → reads (OuterReading Q e o F' H') ∧
          Equivalent (OuterReading Q e o F' H' x) H') ∧
        (∀ Φ, reads Φ → ∀ u, Equivalent (Φ u) (OuterReading Q e o F' (Φ x) u))
      resolution o F' ∧ resolution e G' ∧
      CycleReading Q e o K r R' B' (CyclicMean Q e o t x y z) ∧
      (∀ F, CycleReading Q e o K r R' B' F →
        (∀ H' a, PowerSpace Q e o K r H' → (F H' a ↔ CyclicMean Q e o t x y z H' a)) ∧
        ¬ (∀ T' H' I' a, TableAction K T' → TableAction L T' →
          PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
          SectionMove T' H' I' → F H' a → F I' a)) ∧
      (∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
        Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
        ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j) ∧
      (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        ∃ H', PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
          ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J') ∧
      (∀ H', PowerSpace Q e o K r H' →
        (SectionMove R' H' H' ↔ ∃ a, Aligned Q e a ∧ Equivalent H' (SectionScale Q e o a B'))) ∧
      (∃ U' V' W', PowerSpace Q e o K r U' ∧ PowerSpace Q e o K r V' ∧ PowerSpace Q e o K r W' ∧
        U' x e ∧ U' y o ∧ U' z o ∧ V' x o ∧ V' y e ∧ V' z o ∧ W' x o ∧ W' y o ∧ W' z e ∧
        CyclicMean Q e o t x y z U' d ∧ CyclicMean Q e o t x y z V' d ∧
        CyclicMean Q e o t x y z W' d ∧
        PlaneFit Q e o U' (BlockTwo Q e o f) d d d o ∧
        SectionMove R' U' V' ∧ SectionMove R' V' W' ∧ SectionMove R' W' U' ∧
        (¬ ∃ a, SectionRatio Q e o U' V' a) ∧ (¬ ∃ a, SectionRatio Q e o V' W' a) ∧
        (¬ ∃ a, SectionRatio Q e o W' U' a) ∧
        (¬ ∃ q, CensusGain Q e o K R' S' U' q) ∧
        (¬ ∃ q, CensusGain Q e o K R' S' V' q) ∧
        (¬ ∃ q, CensusGain Q e o K R' S' W' q) ∧
        Equivalent (SectionAdd Q U' (SectionAdd Q V' W')) B' ∧
        (∀ F' u v, R' u v → ∀ h j,
          (OuterReading Q e o F' U' h u j ↔ OuterReading Q e o F' V' h v j) ∧
          (OuterReading Q e o F' V' h u j ↔ OuterReading Q e o F' W' h v j) ∧
          (OuterReading Q e o F' W' h u j ↔ OuterReading Q e o F' U' h v j)) ∧
        (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
          let H' := SectionAdd Q (SectionScale Q e o a U')
            (SectionAdd Q (SectionScale Q e o b V') (SectionScale Q e o c W'))
          PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
          ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J')) ∧
      ¬ PreservesDiagonal Q e o t K R' ∧ ¬ PreservesDiagonal Q e o t K S' := by
  obtain ⟨x,H',F',G',A',B',C',D',U',V',W',_,_,pair,first,second,all,hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,
    ff,fg,gg,fa,fb,fc,gc,ga,gb,_,_,_,_,_,_,_,_,_,_,_,actions⟩ :=
    particle_coupling_basis w kc lp two three four neg opp ph tp tl rl gap roots
  have select := particle_coupling_select w kc two three mm prod me ne diff actions
  obtain ⟨R',S',test,dual,cl,dl,back,inv,_,fr,gr,fs,gs,only⟩ :=
    particle_factor_complete w kc lp two three pair hb.1.1 fg ph
  obtain ⟨y,xy⟩ := test.1.total x
  obtain ⟨z,xz⟩ := dual.1.total x
  obtain ⟨row,left,right⟩ := particle_cyclic_points w kc two three first second hf.1 hg.1
    hf.2.2 hg.2.2 fr gr fs gs aa bb ph xy xz
  obtain ⟨_,_,_,ta,tb,_⟩ := particle_trace_lines w kc two three neg opp ph
    fr gr fs gs all hh.1.1 hf.1.1 hg.1.1 ha.1.1 hb.1.1 hc.1.1 ff fg gg fa fb gc gb
  have sq := particle_composition_gain w kc two three test.1 dual.1 ⟨ha.1,ta⟩ ⟨x,e,ha.2.2,am_one_live w⟩ tl
  have mix := particle_composition_gain w kc two three test.1 dual.1 ⟨hb.1,tb⟩ ⟨x,e,hb.2.2,am_one_live w⟩ tp
  obtain ⟨allowed,law⟩ := particle_alternating_read w kc lp two three four neg tl rl gap sq mix
  have rigid := particle_coupling_rigid w kc lp two three select first second pair hf.1 hg.1 hf.2.2 hg.2.2
    hf.2.1 hg.2.1 ha.1 hb.1 hc.1 hu.1 hv.1 ff fg gg fb fc ga gb
  have result := particle_cyclic_group w kc lp two three neg mn mm nn prod td row left right
    test.1 dual.1 cl back xy xz hb.1 hb.2.2 ((test.2.1 xy e).mp hb.2.2)
    ((dual.2.1 xz e).mp hb.2.2) (fun T' => (rigid T').2)
  have iso := result.2.2.2.1
  have zero : SectionOrder Q e o K o := (particle_spectrum w kc two three).mpr (.inl am_refl)
  have one : SectionOrder Q e o K e := (particle_spectrum w kc two three).mpr (.inr (.inl am_refl))
  exact ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,ha.1,hb.1,ff,fg,
    test,dual,cl,dl,only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,
    fun _ _ => particle_alternating_center w kc lp two three pair hf.1 hg.1 roots actions,
    actions,select,particle_cyclic_first w kc lp two three four select iso zero hf,
    particle_cyclic_first w kc lp two three four select iso one hg,result⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCyclicReturn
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

/-- At every admitted unit, use the complementary motions themselves
    to measure the independent entries at each primitive weight. -/
theorem particle_cyclic_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=

      ∃ f r t k g h l p d, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      IntrinsicSum Q e g o ∧ IntrinsicSum Q r h o ∧
      am_mul Q e o t l g ∧ am_mul Q e o t p r ∧ IntrinsicSum Q e l p ∧
      am_mul Q e o t d e ∧ IntrinsicSum Q d l o ∧ IntrinsicSum Q d p e ∧
      ¬ SameRow Q p l ∧ (∃ c, IntrinsicSum Q l l c ∧ IntrinsicSum Q p c o) ∧
      (¬ ∃ a b, IntrinsicSum Q a a l ∧ IntrinsicSum Q a b p ∧ IntrinsicSum Q b b l) ∧
      PlaneFrame Q e o e e f ∧
      SharedAtom Q e o K L (PowerSpace Q e o K e) ∧ SharedAtom Q e o K L (PowerSpace Q e o K r) ∧
      (∀ F : (X → X → Prop) → X → Prop,
      (∀ H' a b, PowerSpace Q e o K r H' → F H' a → F H' b → SameRow Q a b) →
      (∀ H' s a b, PowerSpace Q e o K r H' → am_mul Q e o s a b → F H' a →
        F (SectionScale Q e o s H') b) →
      (∀ T' H' J' a, TableAction K T' → TableAction L T' →
        PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
        SectionMove T' H' J' → F H' a → F J' a) →
      ∀ H' a, PowerSpace Q e o K r H' → F H' a → SameRow Q a o) ∧
      (∃ a b, SixthPair Q e o a b) ∧
      ∀ a b, SixthPair Q e o a b →
        Critical Q e o a ∧ Critical Q e o b ∧
        (∃ z, IntrinsicSum Q b z a ∧ NormAt Q e o z t ∧
          ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L z I F R) ∧
        ∃ m n, am_mul Q e o a a m ∧ am_mul Q e o b b n ∧
        ¬ SameRow Q m e ∧ ¬ SameRow Q n e ∧ ¬ SameRow Q m n ∧
        am_mul Q e o m m n ∧ am_mul Q e o n n m ∧ am_mul Q e o m n e ∧
        (∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n) ∧
        ∃ x y z F' G' A' B' R' S',
          PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
          (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
          (PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e) ∧
          (PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e) ∧
          PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧
          SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧
          SplitMotion Q K B' R' ∧ SplitMotion Q K B' S' ∧ TableAction L R' ∧ TableAction L S' ∧
          (∀ T', SplitMotion Q K B' T' → Equivalent T' R' ∨ Equivalent T' S') ∧
          R' x y ∧ S' x z ∧ (∀ u v, R' u v ↔ S' v u) ∧
          MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
          MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a ∧
          BlockTwo Q e o f x e e e o ∧ BlockTwo Q e o f y m e n o ∧ BlockTwo Q e o f z n e m o ∧
          (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
          (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l) ∧
          (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
          (∃ Φ, ProductReading Q e o K L Φ ∧
              (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
              (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
            (∀ Φ, ProductReading Q e o K L Φ →
              (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
              (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
              (∀ z, Φ e o z ↔ SameRow Q z l) ∧ (∀ z, Φ e e z ↔ SameRow Q z p) ∧
              (∀ z, Φ t e z ↔ SameRow Q z o) ∧ (∀ z, Φ t r z ↔ SameRow Q z e)) ∧
          (∀ Φ Ψ, AreaProduct Q e o f Φ F' → AreaProduct Q e o f Ψ G' →
            ∀ T', (TableAction K T' ∧ JointGain Q e o T' Φ e ∧ JointGain Q e o T' Ψ e) ↔
              (TableAction K T' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove T' H' H')) ∧
          (∀ T', (TableAction K T' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove T' H' H') ↔
            Equivalent T' (am_mul Q e o e) ∨ Equivalent T' (am_mul Q e o m) ∨
              Equivalent T' (am_mul Q e o n)) ∧
          (∀ Φ, Coupling Q e o t K Φ ↔
              (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
              (∀ x, PowerSpace Q e o K r (Φ x))) ∧
          let resolution := fun (i : X) (F' : X → X → Prop) =>
            let reads := fun Φ : X → X → X → Prop => Coupling Q e o t K Φ ∧
              ∀ y, AxisWeight Q e o K L i (fun v z => Φ v y z)
            (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
              ∃ Φ, reads Φ ∧ Φ x x a ∧ Φ x y b ∧ Φ x z c ∧
                ∀ Ψ, reads Ψ → Ψ x x a → Ψ x y b → Ψ x z c → ∀ u, Equivalent (Φ u) (Ψ u)) ∧
            (∀ H', PowerSpace Q e o K r H' → reads (OuterReading Q e o F' H') ∧
              Equivalent (OuterReading Q e o F' H' x) H') ∧
            (∀ Φ, reads Φ → ∀ u, Equivalent (Φ u) (OuterReading Q e o F' (Φ x) u))
          resolution o F' ∧ resolution e G' ∧
          CycleReading Q e o K r R' B' (CyclicMean Q e o t x y z) ∧
          (∀ F, CycleReading Q e o K r R' B' F →
            (∀ H' a, PowerSpace Q e o K r H' → (F H' a ↔ CyclicMean Q e o t x y z H' a)) ∧
            ¬ (∀ T' H' I' a, TableAction K T' → TableAction L T' →
              PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
              SectionMove T' H' I' → F H' a → F I' a)) ∧
          (∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
            Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
            ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j) ∧
          (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
            ∃ H', PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
              ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J') ∧
          (∀ H', PowerSpace Q e o K r H' →
            (SectionMove R' H' H' ↔ ∃ a, Aligned Q e a ∧ Equivalent H' (SectionScale Q e o a B'))) ∧
          (∃ U' V' W', PowerSpace Q e o K r U' ∧ PowerSpace Q e o K r V' ∧ PowerSpace Q e o K r W' ∧
            U' x e ∧ U' y o ∧ U' z o ∧ V' x o ∧ V' y e ∧ V' z o ∧ W' x o ∧ W' y o ∧ W' z e ∧
            CyclicMean Q e o t x y z U' d ∧ CyclicMean Q e o t x y z V' d ∧
            CyclicMean Q e o t x y z W' d ∧
            PlaneFit Q e o U' (BlockTwo Q e o f) d d d o ∧
            SectionMove R' U' V' ∧ SectionMove R' V' W' ∧ SectionMove R' W' U' ∧
            (¬ ∃ a, SectionRatio Q e o U' V' a) ∧ (¬ ∃ a, SectionRatio Q e o V' W' a) ∧
            (¬ ∃ a, SectionRatio Q e o W' U' a) ∧
            (¬ ∃ q, CensusGain Q e o K R' S' U' q) ∧
            (¬ ∃ q, CensusGain Q e o K R' S' V' q) ∧
            (¬ ∃ q, CensusGain Q e o K R' S' W' q) ∧
            Equivalent (SectionAdd Q U' (SectionAdd Q V' W')) B' ∧
            (∀ F' u v, R' u v → ∀ h j,
              (OuterReading Q e o F' U' h u j ↔ OuterReading Q e o F' V' h v j) ∧
              (OuterReading Q e o F' V' h u j ↔ OuterReading Q e o F' W' h v j) ∧
              (OuterReading Q e o F' W' h u j ↔ OuterReading Q e o F' U' h v j)) ∧
            (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
              let H' := SectionAdd Q (SectionScale Q e o a U')
                (SectionAdd Q (SectionScale Q e o b V') (SectionScale Q e o c W'))
              PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
              ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J')) ∧
          ¬ PreservesDiagonal Q e o t K R' ∧ ¬ PreservesDiagonal Q e o t K S'
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨t,three⟩ := add r e
  obtain ⟨k,four⟩ := add t e
  obtain ⟨g,neg⟩ := (an_group w).reversible.onto e o
  obtain ⟨h,opp⟩ := (an_group w).reversible.onto r o
  obtain ⟨d,p,l,td,tp,tl,dp,dl,diff,gap,sum,_⟩ := particle_third_balance w two three neg
  have rl := az_diff_axis w (ad_axis w (am_reverse w td)) (ad_axis w (am_zero_left (x:=e))) dl
  obtain ⟨_,lin,quad,_⟩ := particle_four_atoms w kc lp two three four
  refine ⟨f,r,t,k,g,h,l,p,d,two,three,four,neg,opp,tl,tp,gap,td,dl,dp,diff,sum,
    particle_composition_obstruction w two diff,particle_primitive_basis w,lin,quad,
    particle_cyclic_scalar w kc lp two,sixth_pair w,?_⟩
  intro a b ph
  obtain ⟨_,ca,cb,_⟩ := particle_factor_six w ph
  obtain ⟨z,bz,norm,_,graph⟩ := particle_factor_gap w kc lp two three ph
  obtain ⟨m,bm,aa,_⟩ := particle_trace_phase w ph neg
  obtain ⟨n,an,bb,_⟩ := particle_trace_phase w (sixth_reverse w ph) neg
  obtain ⟨me,ne,dist,mm,nn,mn,roots⟩ := particle_center_roots w ph aa bb
  obtain ⟨s,ms⟩ := add m n
  have mg := (ag_rows w am_refl am_refl
    (an_unique w (raq_neg_add w bm an (sixth_reverse w ph).2.1 ms) neg)).mp ms
  exact ⟨ca,cb,⟨z,bz,norm,graph⟩,m,n,aa,bb,me,ne,dist,mm,nn,mn,roots,
    particle_cyclic_frame w kc lp two three four neg opp ph tp tl rl gap roots td aa bb mg mm nn mn me ne dist⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMetricColumn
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

/-- The quadratic coefficient of a compact column on every ray. -/
def QuadraticColumn (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    (r y : X) (H' : X → X → Prop) : Prop :=
  PowerSpace Q e o K r H' ∧
    ∀ x a b c d, RayLaw Q e o (fun u z => K u y z) x a b c d → H' x c


/-- Every column has one such component up to pointwise equivalence. -/
theorem particle_metric_column (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (y : X) :
    ∃ H', QuadraticColumn Q e o K r y H' ∧
      ∀ I', QuadraticColumn Q e o K r y I' → Equivalent H' I' := by
  have sec := particle_column Q e o K y
  obtain ⟨_,turn⟩ := turn_exists w
  obtain ⟨_,_,H',_,_,_,sh,_,_,_,power,_,take,_⟩ :=
    particle_components w kc two three sec turn
  have col : QuadraticColumn Q e o K r y H' :=
    ⟨⟨sh,power⟩,fun _ _ _ _ _ law => (take _ _ _ _ _ law).2.2.1⟩
  refine ⟨H',col,?_⟩
  intro I' other x z
  obtain ⟨_,_,_,_,law⟩ := (particle_span w kc two three sec x).2
  have hx := col.2 _ _ _ _ _ law
  have ix := other.2 _ _ _ _ _ law
  exact ⟨fun hz => particle_section_rows w kc other.1.1 ix
      (particle_section_single w kc two three sh hx hz),
    fun iz => particle_section_rows w kc sh hx
      (particle_section_single w kc two three other.1.1 ix iz)⟩


/-- Its value is three times the square of the recovered pairing. -/
theorem particle_metric_value (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (col : QuadraticColumn Q e o K r y H') (xy : ap_value Q e o x y a)
    (aa : am_mul Q e o a a b) (tb : am_mul Q e o t b c) : H' x c := by
  obtain ⟨_,ab,_⟩ := am_total w xy.1 b
  obtain ⟨_,ta,_⟩ := am_total w (ad_axis w tb) a
  exact col.2 _ _ _ _ _ (particle_column_law w kc two three xy aa ab ta tb)


/-- Exchanging the arguments conjugates the quadratic reading. -/
theorem particle_metric_conjugate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (col : QuadraticColumn Q e o K r y H') (other : QuadraticColumn Q e o K r x I')
    (hx : H' x a) (iy : I' y b) : am_star Q e o a b := by
  obtain ⟨i,xy,_⟩ := ap_total w x y
  obtain ⟨j,yx,_⟩ := ap_total w y x
  have ij := aq_star w xy yx
  have tt := rc_self w (rc_succ (rc_succ (count_one w) two) three)
  have rt := am_star_axis w tt
  obtain ⟨l,ii,_⟩ := am_total w xy.1 i
  obtain ⟨m,jj,_⟩ := am_total w yx.1 j
  obtain ⟨_,tl,_⟩ := am_total w rt l
  obtain ⟨_,tm,_⟩ := am_total w rt m
  have ha := particle_metric_value w kc two three col xy ii tl
  have ib := particle_metric_value w kc two three other yx jj tm
  exact am_star_move w (particle_grade_star_mul w tt (particle_grade_star_mul w ij ij ii jj) tl tm)
    (particle_section_single w kc two three col.1.1 ha hx)
    (particle_section_single w kc two three other.1.1 ib iy)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMetricPair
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

/-- Evaluate a linear combination of the measured quadratic columns
    against the conjugate readings of a second section. Quantification
    over relations expresses the least closure under the section laws. -/
def ColumnPair (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) (r : X)
    (H' I' : X → X → Prop) (a : X) : Prop :=
  ∀ P : (X → X → Prop) → X → Prop,
    (∀ y C' b c, QuadraticColumn Q e o K r y C' → I' y b → am_star Q e o b c → P C' c) →
    (∀ F' s b c, P F' b → am_mul Q e o s b c → P (SectionScale Q e o s F') c) →
    (∀ F' G' b c d, P F' b → P G' c → IntrinsicSum Q b c d → P (SectionAdd Q F' G') d) →
    (∀ F' G' b c, P F' b → Equivalent F' G' → SameRow Q b c → P G' c) →
    P H' a


theorem particle_metric_base (col : QuadraticColumn Q e o K r y H') (hit : I' y b)
    (star : am_star Q e o b a) : ColumnPair Q e o K r H' I' a :=
  fun _ read _ _ _ => read _ _ _ _ col hit star


theorem particle_metric_scale (val : ColumnPair Q e o K r H' I' a) (mul : am_mul Q e o s a b) :
    ColumnPair Q e o K r (SectionScale Q e o s H') I' b :=
  fun P read scale add eq => scale _ _ _ _ (val P read scale add eq) mul


theorem particle_metric_add (left : ColumnPair Q e o K r F' I' a)
    (right : ColumnPair Q e o K r G' I' b) (sum : IntrinsicSum Q a b c) :
    ColumnPair Q e o K r (SectionAdd Q F' G') I' c :=
  fun P read scale add eq => add _ _ _ _ _ (left P read scale add eq) (right P read scale add eq) sum


theorem particle_metric_move (val : ColumnPair Q e o K r H' I' a)
    (equiv : Equivalent H' G') (same : SameRow Q a b) : ColumnPair Q e o K r G' I' b :=
  fun P read scale add eq => eq _ _ _ _ (val P read scale add eq) equiv same

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMetricMotion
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

/-- A motion carries a quadratic column to the column at the moved
    label. Following the same motion through the construction of the
    first section therefore preserves its pairing with the second. -/
theorem particle_metric_motion (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K R') (fh : SectionMove R' H' F') (ig : SectionMove R' I' G')
    (value : ColumnPair Q e o K r H' I' a) : ColumnPair Q e o K r F' G' a := by
  have moved : ∃ J', SectionMove R' H' J' ∧ ColumnPair Q e o K r J' G' a := by
    refine value (fun U' b => ∃ V', SectionMove R' U' V' ∧ ColumnPair Q e o K r V' G' b)
      ?_ ?_ ?_ ?_
    · intro y C' b c col hit star
      obtain ⟨u,yu⟩ := ck.total y
      obtain ⟨D',other,_⟩ := particle_metric_column w kc two three u
      refine ⟨D',?_,particle_metric_base other ((ig yu b).mp hit) star⟩
      intro x v xv z
      obtain ⟨p,xy,_⟩ := ap_total w x y
      obtain ⟨q,pp,_⟩ := am_total w xy.1 p
      obtain ⟨d,tq,_⟩ := am_total w (an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three) q
      have vu := (hs_action_linear w kc lp ck).1 xv yu xy
      have xd := particle_metric_value w kc two three col xy pp tq
      have vd := particle_metric_value w kc two three other vu pp tq
      exact ⟨fun xz => particle_section_rows w kc other.1.1 vd
          (particle_section_single w kc two three col.1.1 xd xz),
        fun vz => particle_section_rows w kc col.1.1 xd
          (particle_section_single w kc two three other.1.1 vd vz)⟩
    · rintro U' s b c ⟨V',uv,val⟩ sb
      exact ⟨SectionScale Q e o s V',section_scale (R:=R') (F:=U') (G:=V') uv,
        particle_metric_scale val sb⟩
    · rintro U' V' b c d ⟨A',ua,left⟩ ⟨B',vb,right⟩ bc
      exact ⟨SectionAdd Q A' B',section_add (R:=R') (F:=U') (G:=A') (H:=V') (J:=B') ua vb,
        particle_metric_add left right bc⟩
    rintro U' V' b c ⟨W',uw,val⟩ eq bc
    exact ⟨W',fun {x y} xy z => (eq x z).symm.trans (uw xy z),
      particle_metric_move val (fun _ _ => Iff.rfl) bc⟩
  obtain ⟨J',hj,paired⟩ := moved
  refine particle_metric_move paired ?_ am_refl
  intro y b
  obtain ⟨x,xy⟩ := ck.onto y
  exact (hj xy b).symm.trans (fh xy b)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMetricRight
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

/-- Changing the presentation of the second argument preserves the pairing. -/
theorem particle_metric_right_move (eq : Equivalent F' G')
    (val : ColumnPair Q e o K r H' F' a) : ColumnPair Q e o K r H' G' a := by
  intro R read scale add move
  exact val R (fun y C' b c col hit star => read y C' b c col ((eq y b).mp hit) star)
    scale add move


/-- The two sections have scalar readings separately, so their adjoints
    exist before addition, even when the readings cancel. -/
theorem particle_metric_right_sum (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (val : ColumnPair Q e o K r H' (SectionAdd Q F' G') a) :
    ∃ b c, ColumnPair Q e o K r H' F' b ∧ ColumnPair Q e o K r H' G' c ∧
      IntrinsicSum Q b c a := by
  have add := (an_group w).reversible.toProbeSum.total
  refine val (fun C' d => ∃ b c, ColumnPair Q e o K r C' F' b ∧
    ColumnPair Q e o K r C' G' c ∧ IntrinsicSum Q b c d) ?_ ?_ ?_ ?_
  · rintro y C' i j col ⟨u,v,fu,gv,uv⟩ ij
    obtain ⟨b,_,ub,_⟩ := am_star_total w (particle_section_aligned w kc sf fu)
    obtain ⟨c,_,vc,_⟩ := am_star_total w (particle_section_aligned w kc sg gv)
    obtain ⟨_,bc⟩ := add b c
    have same := am_star_congr w (ap_star_add w ub vc uv bc) ij am_refl
    exact ⟨b,c,particle_metric_base col fu ub,particle_metric_base col gv vc,
      (ag_rows w am_refl am_refl same).mp bc⟩
  · rintro _ _ _ _ ⟨b,c,fb,gc,bc⟩ mul
    obtain ⟨_,sb,_⟩ := am_total w (ad_axis w mul) b
    obtain ⟨_,sc,_⟩ := am_total w (ad_axis w mul) c
    exact ⟨_,_,particle_metric_scale fb sb,particle_metric_scale gc sc,
      ag_distrib w bc sb sc mul⟩
  · rintro _ _ _ _ _ ⟨b,c,fb,gc,bc⟩ ⟨u,v,fu,gv,uv⟩ sum
    obtain ⟨_,bu⟩ := add b u
    obtain ⟨_,cv⟩ := add c v
    exact ⟨_,_,particle_metric_add fb fu bu,particle_metric_add gc gv cv,
      raq_medial w bc uv bu cv sum⟩
  rintro _ _ _ _ ⟨b,c,fb,gc,bc⟩ eq same
  exact ⟨b,c,particle_metric_move fb eq am_refl,particle_metric_move gc eq am_refl,
    (ag_rows w am_refl am_refl same).mp bc⟩


/-- A right multiplier acts by its adjoint on the resulting scalar. -/
theorem particle_metric_right_scale (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (star : am_star Q e o s t)
    (val : ColumnPair Q e o K r H' (SectionScale Q e o s F') a) :
    ∃ b, ColumnPair Q e o K r H' F' b ∧ am_mul Q e o t b a := by
  have rt := am_star_axis w (am_star_rev w star)
  refine val (fun C' d => ∃ b, ColumnPair Q e o K r C' F' b ∧ am_mul Q e o t b d)
    ?_ ?_ ?_ ?_
  · rintro y C' i j col ⟨u,fu,su⟩ ij
    obtain ⟨b,_,ub,_⟩ := am_star_total w (particle_section_aligned w kc sf fu)
    obtain ⟨_,tb,_⟩ := am_total w rt b
    have same := am_star_congr w (particle_grade_star_mul w star ub su tb) ij am_refl
    exact ⟨b,particle_metric_base col fu ub,am_move w tb am_refl am_refl same⟩
  · rintro _ _ _ _ ⟨b,fb,tb⟩ mul
    obtain ⟨_,ub,_⟩ := am_total w (ad_axis w mul) b
    exact ⟨_,particle_metric_scale fb ub,particle_trace_commute w tb ub mul⟩
  · rintro _ _ _ _ _ ⟨b,fb,tb⟩ ⟨c,fc,tc⟩ sum
    obtain ⟨d,bc⟩ := (an_group w).reversible.toProbeSum.total b c
    obtain ⟨_,td,_⟩ := am_total w rt d
    exact ⟨d,particle_metric_add fb fc bc,
      am_move w td am_refl am_refl ((an_group w).single (ag_distrib w bc tb tc td) sum)⟩
  rintro _ _ _ _ ⟨b,fb,tb⟩ eq same
  exact ⟨b,particle_metric_move fb eq am_refl,am_move w tb am_refl am_refl same⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMetricReproduce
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

/-- The left section stays quadratic and the value stays on the
    scalar axis through each operation generating a column pairing. -/
theorem particle_metric_member (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (value : ColumnPair Q e o K r H' I' a) :
    PowerSpace Q e o K r H' ∧ Aligned Q e a := by
  have space := particle_power_space w kc lp r
  refine value (fun F' b => PowerSpace Q e o K r F' ∧ Aligned Q e b) ?_ ?_ ?_ ?_
  · intro y C' b c col _ star
    exact ⟨col.1,am_star_axis w (am_star_rev w star)⟩
  · rintro F' s b c ⟨pf,rb⟩ sb
    exact ⟨space.2.1.1 s F' (ad_axis w sb) pf,am_closed w sb rb⟩
  · rintro F' G' b c d ⟨pf,rb⟩ ⟨pg,rc⟩ bc
    exact ⟨space.2.1.2 F' G' pf pg,an_sum_axis w rb rc bc⟩
  rintro F' G' b c ⟨pf,rb⟩ eq bc
  exact ⟨space.2.2.1 F' G' pf eq,ad_axis w (am_move w (am_one_right w rb) bc am_refl am_refl)⟩


/-- Pairing with the column at y evaluates the first section at y.
    Conjugate symmetry supplies the initial column comparison. -/
theorem particle_metric_reproduce (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (col : QuadraticColumn Q e o K r y I') (value : ColumnPair Q e o K r H' I' a) :
    H' y a := by
  have space := particle_power_space w kc lp r
  refine (value (fun F' b => PowerSpace Q e o K r F' ∧ F' y b) ?_ ?_ ?_ ?_).2
  · intro x C' b c other hit star
    obtain ⟨d,hd⟩ := (particle_span w kc two three other.1.1 y).1
    have bd := particle_metric_conjugate w kc two three col other hit hd
    exact ⟨other.1,particle_section_rows w kc other.1.1 hd (am_star_congr w bd star am_refl)⟩
  · rintro F' s b c ⟨pf,hb⟩ sb
    exact ⟨space.2.1.1 s F' (ad_axis w sb) pf,b,hb,sb⟩
  · rintro F' G' b c d ⟨pf,hb⟩ ⟨pg,hc⟩ bc
    exact ⟨space.2.1.2 F' G' pf pg,b,c,hb,hc,bc⟩
  rintro F' G' b c ⟨pf,hb⟩ eq bc
  exact ⟨space.2.2.1 F' G' pf eq,(eq y c).mp (particle_section_rows w kc pf.1 hb bc)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMetricHermitian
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

/-- Conjugacy follows by reducing either representation to its
    measured columns. No choice of coordinates enters the proof. -/
theorem particle_metric_hermitian (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (left : ColumnPair Q e o K r H' I' a)
    (right : ColumnPair Q e o K r I' H' b) : am_star Q e o a b := by
  have rule : PowerSpace Q e o K r I' ∧
      ∀ c, ColumnPair Q e o K r H' I' c → am_star Q e o c b := by
    have space := particle_power_space w kc lp r
    apply right (fun J' v => PowerSpace Q e o K r J' ∧
      ∀ c, ColumnPair Q e o K r H' J' c → am_star Q e o c v)
    · intro y C' u v col hit star
      refine ⟨col.1,?_⟩
      intro c val
      have ph := (particle_metric_member w kc lp val).1
      have other := particle_metric_reproduce w kc lp two three col val
      exact am_star_move w star (particle_section_single w kc two three ph.1 hit other) am_refl
    · rintro J' s u v ⟨pj,eq⟩ su
      have rs := ad_axis w su
      refine ⟨space.2.1.1 s _ rs pj,?_⟩
      intro c val
      obtain ⟨t,_,star,_⟩ := am_star_total w rs
      obtain ⟨d,hd,td⟩ := particle_metric_right_scale w kc pj.1 star val
      exact particle_grade_star_mul w (am_star_rev w star) (eq d hd) td su
    · rintro J' F' u v z ⟨pj,first⟩ ⟨pf,second⟩ uv
      refine ⟨space.2.1.2 _ _ pj pf,?_⟩
      intro c val
      obtain ⟨d,k,hd,hk,dk⟩ := particle_metric_right_sum w kc pj.1 pf.1 val
      exact ap_star_add w (first d hd) (second k hk) dk uv
    rintro J' F' u v ⟨pj,eq⟩ same uv
    refine ⟨space.2.2.1 _ _ pj same,?_⟩
    intro c val
    have rev : Equivalent F' J' := fun x z => (same x z).symm
    exact am_star_move w (eq c (particle_metric_right_move rev val)) am_refl uv
  exact rule.2 a left


/-- Any two expansions against the same section agree as soon as
    a reverse expansion exists. -/
theorem particle_metric_single (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (pi : PowerSpace Q e o K r I')
    (ha : ColumnPair Q e o K r H' I' a)
    (hb : ColumnPair Q e o K r H' I' b) : SameRow Q a b := by
  obtain ⟨c,rev⟩ := all I' H' pi (particle_metric_member w kc lp ha).1
  exact am_star_congr w (am_star_rev w (particle_metric_hermitian w kc lp two three ha rev))
    (am_star_rev w (particle_metric_hermitian w kc lp two three hb rev)) am_refl

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMetricSeparation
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

/-- Testing against the quadratic columns detects every point value.
    Conversely a section vanishing everywhere agrees with its zero
    multiple, whose pairing is zero against any quadratic section. -/
theorem particle_metric_separation (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (ph : PowerSpace Q e o K r H') :
    (∀ I', PowerSpace Q e o K r I' → ColumnPair Q e o K r H' I' o) ↔ ∀ x, H' x o := by
  constructor
  · intro test x
    obtain ⟨I',col,_⟩ := particle_metric_column w kc two three x
    exact particle_metric_reproduce w kc lp two three col (test I' col.1)
  intro zero I' pi
  obtain ⟨a,value⟩ := all H' I' ph pi
  have eq : Equivalent (SectionScale Q e o o H') H' := by
    intro x b
    constructor
    · rintro ⟨c,_,cb⟩
      exact particle_section_rows w kc ph.1 (zero x) (am_congr w am_zero_left cb am_refl am_refl)
    intro hb
    exact ⟨o,zero x,am_move w am_zero_left am_refl am_refl
      (particle_section_single w kc two three ph.1 (zero x) hb)⟩
  exact particle_metric_move (particle_metric_scale value am_zero_left) eq am_refl


/-- The three point readings of the first section are the coefficients
    for its pairing against any second section with the given values. -/
theorem particle_metric_expansion (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (_two : IntrinsicSum Q e e r) (_three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (hx : H' x a) (hy : H' y b) (hz : H' z c)
    (synth : ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      let H' := SectionAdd Q (SectionScale Q e o a U')
        (SectionAdd Q (SectionScale Q e o b V') (SectionScale Q e o c W'))
      PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
      ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J')
    (hu : ColumnPair Q e o K r U' I' i) (hv : ColumnPair Q e o K r V' I' j)
    (hw : ColumnPair Q e o K r W' I' k)
    (ai : am_mul Q e o a i p) (bj : am_mul Q e o b j q) (ck : am_mul Q e o c k s)
    (qs : IntrinsicSum Q q s v) (sum : IntrinsicSum Q p v u) :
    ColumnPair Q e o K r H' I' u := by
  obtain ⟨_,_,_,_,eq⟩ := synth a b c (particle_section_aligned w kc ph.1 hx)
    (particle_section_aligned w kc ph.1 hy) (particle_section_aligned w kc ph.1 hz)
  have combined := particle_metric_add (particle_metric_scale hu ai)
    (particle_metric_add (particle_metric_scale hv bj) (particle_metric_scale hw ck) qs) sum
  exact particle_metric_move combined (eq H' ph hx hy hz) am_refl

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMetricLaws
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

/-- For every second section, the column readings have a unique
    single-valued linear extension to the quadratic space. -/
theorem particle_metric_laws (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a) :
    (∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a) ∧
    (∀ H' I' a b, PowerSpace Q e o K r I' →
      ColumnPair Q e o K r H' I' a → ColumnPair Q e o K r H' I' b → SameRow Q a b) ∧
    (∀ y, ∃ C', QuadraticColumn Q e o K r y C' ∧
      (∀ J', QuadraticColumn Q e o K r y J' → Equivalent C' J') ∧
      ∀ H' a, PowerSpace Q e o K r H' → (ColumnPair Q e o K r H' C' a ↔ H' y a)) ∧
    (∀ H' I' a b, ColumnPair Q e o K r H' I' a → ColumnPair Q e o K r I' H' b →
      am_star Q e o a b) ∧
    (∀ T' H' I' F' G' a, TableAction K T' → SectionMove T' H' F' → SectionMove T' I' G' →
      ColumnPair Q e o K r H' I' a → ColumnPair Q e o K r F' G' a) ∧
    (∀ H', PowerSpace Q e o K r H' →
      ((∀ I', PowerSpace Q e o K r I' → ColumnPair Q e o K r H' I' o) ↔ ∀ x, H' x o)) ∧
    (∀ I' (F : (X → X → Prop) → X → Prop), PowerSpace Q e o K r I' →
      (∀ y C' b c, QuadraticColumn Q e o K r y C' → I' y b → am_star Q e o b c → F C' c) →
      (∀ H' s a b, PowerSpace Q e o K r H' → F H' a → am_mul Q e o s a b →
        F (SectionScale Q e o s H') b) →
      (∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
        F H' a → F J' b → IntrinsicSum Q a b c → F (SectionAdd Q H' J') c) →
      (∀ H' J' a b, PowerSpace Q e o K r H' → F H' a → Equivalent H' J' → SameRow Q a b →
        F J' b) →
      (∀ H' a b, PowerSpace Q e o K r H' → F H' a → F H' b → SameRow Q a b) →
      ∀ H' a, PowerSpace Q e o K r H' → (F H' a ↔ ColumnPair Q e o K r H' I' a)) := by
  refine ⟨all,fun _ _ _ _ => particle_metric_single w kc lp two three all,?_,
    fun _ _ _ _ => particle_metric_hermitian w kc lp two three,
    fun _ _ _ _ _ _ => particle_metric_motion w kc lp two three,
    fun _ => particle_metric_separation w kc lp two three all,?_⟩
  · intro y
    obtain ⟨C',col,unique⟩ := particle_metric_column w kc two three y
    refine ⟨C',col,unique,?_⟩
    intro H' a ph
    refine ⟨particle_metric_reproduce w kc lp two three col,?_⟩
    intro ha
    obtain ⟨b,hb⟩ := all H' C' ph col.1
    have hit := particle_metric_reproduce w kc lp two three col hb
    exact particle_metric_move hb (fun _ _ => Iff.rfl)
      (particle_section_single w kc two three ph.1 hit ha)
  intro I' F pi read scale add move single H' a ph
  have includePair : ∀ J' b, ColumnPair Q e o K r J' I' b → F J' b := by
    intro J' b pair
    have space := particle_power_space w kc lp r
    have proof : PowerSpace Q e o K r J' ∧ F J' b := by
      apply pair (fun J' c => PowerSpace Q e o K r J' ∧ F J' c)
      · exact fun _ _ _ _ col hit star => ⟨col.1,read _ _ _ _ col hit star⟩
      · rintro A' s i j ⟨pa,fa⟩ si
        exact ⟨space.2.1.1 s _ (ad_axis w si) pa,scale _ _ _ _ pa fa si⟩
      · rintro A' B' i j k ⟨pa,fa⟩ ⟨pb,fb⟩ ij
        exact ⟨space.2.1.2 _ _ pa pb,add _ _ _ _ _ pa pb fa fb ij⟩
      rintro A' B' i j ⟨pa,fa⟩ eq ij
      exact ⟨space.2.2.1 _ _ pa eq,move _ _ _ _ pa fa eq ij⟩
    exact proof.2
  refine ⟨?_,includePair H' a⟩
  intro fa
  obtain ⟨b,val⟩ := all H' I' ph pi
  exact particle_metric_move val (fun _ _ => Iff.rfl)
    (single H' b a ph (includePair H' b val) fa)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMetricNumbers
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

/-- Distribute the same six units as four plus two. The difference
    between the two products is itself a product of live entries,
    and subtracting one unit from six gives the successor of four. -/
theorem particle_metric_numbers (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (four : IntrinsicSum Q t e k) (twelve : am_mul Q e o t k l)
    (six : IntrinsicSum Q t t s) (neg : IntrinsicSum Q e g o) :
    am_mul Q e o r r k ∧ ∃ j u v p h,
      IntrinsicSum Q l s j ∧ am_mul Q e o s t j ∧ am_mul Q e o s l u ∧
      IntrinsicSum Q u v p ∧ IntrinsicSum Q j v o ∧ ¬ SameRow Q p o ∧
      Aligned Q e p ∧ IntrinsicSum Q s g h ∧ IntrinsicSum Q k e h ∧ ¬ SameRow Q h o ∧
      am_mul Q e o j t p := by
  have rr := (ri_double w two).mpr (az_rotate w three two four)
  have rt := (ri_double w two).mpr six
  have kr := particle_regroup w four (an_swap w three) six
  have axis := ad_axis w twelve
  have rk := an_sum_axis w axis am_unit four
  have rs := an_sum_axis w axis axis six
  obtain ⟨j,st,_⟩ := am_total w rs t
  obtain ⟨u,sl,_⟩ := am_total w rs l
  have ls := ad_right w (an_group w) kr (aq_comm w twelve rk) rt st
  have jk := am_compose w st twelve sl
  have rj := am_closed w st axis
  obtain ⟨p,jt,_⟩ := am_total w rj t
  obtain ⟨v,jv,_⟩ := (an_group w).inverse j
  have pj := ag_distrib w four jt (am_one_right w rj) jk
  have cr := rc_succ (count_one w) two
  have nt := roc_live w cr three
  have ns := aq_live w rt (ri_two_live w two) nt
  have np := aq_live w jt (aq_live w st ns nt) nt
  obtain ⟨h,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  have he := particle_regroup w ke two kr
  have nh := roc_live w (rc_succ (rc_succ cr three) four) ke
  exact ⟨rr,j,u,v,p,h,ls,st,sl,ro_back w pj jv,jv,np,am_closed w jt axis,ro_back w he neg,ke,nh,jt⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMetricLift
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

/-- At each probe the sum of the three columns is the same.
    Subtracting it from the scaled first column gives p at the
    first probe and zero at both others. These three readings
    identify the entire scaled section. -/
theorem particle_metric_lift (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (six : IntrinsicSum Q t t s) (lj : IntrinsicSum Q l s j)
    (st : am_mul Q e o s t j) (sl : am_mul Q e o s l u)
    (uv : IntrinsicSum Q u v p) (jv : IntrinsicSum Q j v o)
    (neg : IntrinsicSum Q e g o) (rs : Aligned Q e s) (rp : Aligned Q e p)
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B')
    (pc : PowerSpace Q e o K r C') (pu : PowerSpace Q e o K r U')
    (ax : A' x l) (ay : A' y t) (az : A' z t)
    (bx : B' x t) (by' : B' y l) (bz : B' z t)
    (cx : C' x t) (cy : C' y t) (cz : C' z l)
    (ux : U' x e) (uy : U' y o) (uz : U' z o) :
    Equivalent (SectionAdd Q (SectionScale Q e o s A')
      (SectionScale Q e o g (SectionAdd Q A' (SectionAdd Q B' C'))))
      (SectionScale Q e o p U') := by
  obtain ⟨scale,add⟩ := (particle_power_space w kc lp r).2.1
  obtain ⟨a,lt⟩ := (an_group w).reversible.toProbeSum.total l t
  have ta := an_swap w (particle_regroup w lt six lj)
  have gj := sign_mul w neg jv
  have sum := add _ _ pa (add _ _ pb pc)
  have diff := add _ _ (scale s _ rs pa) (scale g _ (ad_axis w gj) sum)
  exact unique _ _ p o o diff (scale p _ rp pu)
    ⟨u,v,⟨l,ax,sl⟩,⟨j,⟨l,s,ax,⟨t,t,bx,cx,six⟩,lj⟩,gj⟩,uv⟩
    ⟨j,v,⟨t,ay,st⟩,⟨j,⟨t,a,ay,⟨l,t,by',cy,lt⟩,ta⟩,gj⟩,jv⟩
    ⟨j,v,⟨t,az,st⟩,⟨j,⟨t,a,az,⟨t,l,bz,cz,an_swap w lt⟩,ta⟩,gj⟩,jv⟩
    ⟨e,ux,am_one_right w rp⟩ ⟨o,uy,am_zero_right w rp⟩ ⟨o,uz,am_zero_right w rp⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMetricDual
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

/-- Cancel a live scalar on the section and on its evaluated value
    at the same time. -/
theorem particle_metric_divide (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (pu : PowerSpace Q e o K r U') (rp : Aligned Q e p) (np : ¬ SameRow Q p o)
    (pair : ColumnPair Q e o K r (SectionScale Q e o p U') I' b) :
    ∃ a, ColumnPair Q e o K r U' I' a ∧ am_mul Q e o p a b := by
  obtain ⟨q,rq,_,_,pq,qp,_⟩ := am_inverse w rp np
  obtain ⟨a,qb,_⟩ := am_total w rq b
  have eq : Equivalent (SectionScale Q e o q (SectionScale Q e o p U')) U' := by
    intro x y
    constructor
    · rintro ⟨z,⟨v,uv,pv⟩,qz⟩
      exact particle_section_rows w kc pu.1 uv (am_assoc w qp pv am_one_left qz)
    intro hit
    obtain ⟨v,pv,_⟩ := am_total w rp y
    exact ⟨v,⟨y,hit,pv⟩,particle_reassociate w qp pv am_one_left⟩
  exact ⟨a,particle_metric_move (particle_metric_scale pair qb) eq am_refl,
    particle_reassociate w pq qb am_one_left⟩


/-- Apply the same combination to the conjugates of the three values
    of an arbitrary test section. -/
theorem particle_metric_dual (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ca : QuadraticColumn Q e o K r x A') (cb : QuadraticColumn Q e o K r y B')
    (cc : QuadraticColumn Q e o K r z C')
    (eq : Equivalent (SectionAdd Q (SectionScale Q e o s A')
      (SectionScale Q e o g (SectionAdd Q A' (SectionAdd Q B' C'))))
      (SectionScale Q e o p U'))
    (pu : PowerSpace Q e o K r U') (rp : Aligned Q e p) (np : ¬ SameRow Q p o)
    (ix : I' x a) (iy : I' y b) (iz : I' z c)
    (sa : am_star Q e o a A) (sb : am_star Q e o b B) (sc : am_star Q e o c C)
    (bc : IntrinsicSum Q B C u) (sum : IntrinsicSum Q A u v)
    (sv : am_mul Q e o s A h) (gv : am_mul Q e o g v i) (hi : IntrinsicSum Q h i j) :
    ∃ z, ColumnPair Q e o K r U' I' z ∧ am_mul Q e o p z j := by
  have xa := particle_metric_base ca ix sa
  have yb := particle_metric_base cb iy sb
  have zc := particle_metric_base cc iz sc
  have all := particle_metric_add xa (particle_metric_add yb zc bc) sum
  have pair := particle_metric_add (particle_metric_scale xa sv) (particle_metric_scale all gv) hi
  exact particle_metric_divide w kc pu rp np (particle_metric_move pair eq am_refl)


/-- The column expansion exists for every second argument, without
    supposing that a pairing is already available. -/
theorem particle_metric_live (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ca : QuadraticColumn Q e o K r x A') (cb : QuadraticColumn Q e o K r y B')
    (cc : QuadraticColumn Q e o K r z C')
    (eq : Equivalent (SectionAdd Q (SectionScale Q e o s A')
      (SectionScale Q e o g (SectionAdd Q A' (SectionAdd Q B' C'))))
      (SectionScale Q e o p U'))
    (pu : PowerSpace Q e o K r U') (rp : Aligned Q e p) (np : ¬ SameRow Q p o)
    (rs : Aligned Q e s) (neg : IntrinsicSum Q e g o) (pi : PowerSpace Q e o K r I') :
    ∃ z, ColumnPair Q e o K r U' I' z := by
  obtain ⟨a,ix⟩ := (particle_span w kc two three pi.1 x).1
  obtain ⟨b,iy⟩ := (particle_span w kc two three pi.1 y).1
  obtain ⟨c,iz⟩ := (particle_span w kc two three pi.1 z).1
  obtain ⟨A,_,sa,_⟩ := am_star_total w (particle_section_aligned w kc pi.1 ix)
  obtain ⟨B,_,sb,_⟩ := am_star_total w (particle_section_aligned w kc pi.1 iy)
  obtain ⟨C,_,sc,_⟩ := am_star_total w (particle_section_aligned w kc pi.1 iz)
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,bc⟩ := add B C
  obtain ⟨v,sum⟩ := add A u
  obtain ⟨h,sv,_⟩ := am_total w rs A
  obtain ⟨i,gv,_⟩ := am_total w (an_axis w neg).1 v
  obtain ⟨j,hi⟩ := add h i
  obtain ⟨z,val,_⟩ := particle_metric_dual w kc ca cb cc eq pu rp np ix iy iz sa sb sc bc sum sv gv hi
  exact ⟨z,val⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMetricFull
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

/-- Transport the availability of a column expansion along a motion.
    The second argument can be arbitrary since it has a pullback. -/
theorem particle_metric_transport (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K R') (cl : TableAction L R') (uv : SectionMove R' U' V')
    (live : ∀ I', PowerSpace Q e o K r I' → ∃ a, ColumnPair Q e o K r U' I' a) :
    ∀ I', PowerSpace Q e o K r I' → ∃ a, ColumnPair Q e o K r V' I' a := by
  intro I' pi
  obtain ⟨J',pj,pull⟩ := particle_space_pull (particle_power_space w kc lp r) ck cl pi
  obtain ⟨a,ha⟩ := live J' pj
  have move : SectionMove R' J' I' := fun {_ _} xy z => pull _ _ z xy
  exact ⟨a,particle_metric_motion w kc lp two three ck uv move ha⟩


/-- Use the three unit readings to evaluate arbitrary quadratics.
    No assumption that the measured columns span the space is needed. -/
theorem particle_metric_full (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K R') (cl : TableAction L R')
    (uv : SectionMove R' U' V') (vw : SectionMove R' V' W')
    (live : ∀ I', PowerSpace Q e o K r I' → ∃ a, ColumnPair Q e o K r U' I' a)
    (synth : ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      let H' := SectionAdd Q (SectionScale Q e o a U')
        (SectionAdd Q (SectionScale Q e o b V') (SectionScale Q e o c W'))
      PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
      ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J') :
    ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a := by
  intro H' I' ph pi
  have second := particle_metric_transport w kc lp two three ck cl uv live
  have third := particle_metric_transport w kc lp two three ck cl vw second
  obtain ⟨i,ui⟩ := live I' pi
  obtain ⟨j,vj⟩ := second I' pi
  obtain ⟨k,wk⟩ := third I' pi
  obtain ⟨a,ha⟩ := (particle_span w kc two three ph.1 x).1
  obtain ⟨b,hb⟩ := (particle_span w kc two three ph.1 y).1
  obtain ⟨c,hc⟩ := (particle_span w kc two three ph.1 z).1
  have ra := particle_section_aligned w kc ph.1 ha
  have rb := particle_section_aligned w kc ph.1 hb
  have rc := particle_section_aligned w kc ph.1 hc
  obtain ⟨_,_,_,_,eq⟩ := synth a b c ra rb rc
  obtain ⟨A,ai,_⟩ := am_total w ra i
  obtain ⟨B,bj,_⟩ := am_total w rb j
  obtain ⟨C,ck',_⟩ := am_total w rc k
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,bc⟩ := add B C
  obtain ⟨q,au⟩ := add A u
  have combined := particle_metric_add (particle_metric_scale ui ai)
    (particle_metric_add (particle_metric_scale vj bj) (particle_metric_scale wk ck') bc) au
  exact ⟨q,particle_metric_move combined (eq H' ph ha hb hc) am_refl⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMetricTable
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

/-- The three probe values of each argument fix the diagonal and
    off-diagonal pairings. All six cross values coincide and are live. -/
theorem particle_metric_table (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ca : QuadraticColumn Q e o K r x A') (cb : QuadraticColumn Q e o K r y B')
    (cc : QuadraticColumn Q e o K r z C')
    (eq : Equivalent (SectionAdd Q (SectionScale Q e o s A')
      (SectionScale Q e o g (SectionAdd Q A' (SectionAdd Q B' C'))))
      (SectionScale Q e o p U'))
    (pu : PowerSpace Q e o K r U') (rp : Aligned Q e p) (np : ¬ SameRow Q p o)
    (rs : Aligned Q e s) (neg : IntrinsicSum Q e g o) (sg : IntrinsicSum Q s g h)
    (nh : ¬ SameRow Q h o)
    (ux : U' x e) (uy : U' y o) (uz : U' z o)
    (vx : V' x o) (vy : V' y e) (vz : V' z o)
    (wx : W' x o) (wy : W' y o) (wz : W' z e)
    (ck : TableAction K R') (uv : SectionMove R' U' V') (vw : SectionMove R' V' W')
    (wu : SectionMove R' W' U') :
    ∃ α β, am_mul Q e o p α h ∧ am_mul Q e o p β g ∧
      ¬ SameRow Q α o ∧ ¬ SameRow Q β o ∧
      ColumnPair Q e o K r U' U' α ∧ ColumnPair Q e o K r V' V' α ∧
      ColumnPair Q e o K r W' W' α ∧
      ColumnPair Q e o K r U' V' β ∧ ColumnPair Q e o K r V' W' β ∧
      ColumnPair Q e o K r W' U' β ∧
      ColumnPair Q e o K r U' W' β ∧ ColumnPair Q e o K r V' U' β ∧
      ColumnPair Q e o K r W' V' β := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have eo := (zero e).2
  have oe := (zero e).1
  have gg := am_one_right w (an_axis w neg).1
  obtain ⟨α,uu,pa⟩ := particle_metric_dual w kc ca cb cc eq pu rp np ux uy uz
    am_star_one am_star_zero am_star_zero (zero o).1 eo (am_one_right w rs) gg sg
  obtain ⟨β,ab,pb⟩ := particle_metric_dual w kc ca cb cc eq pu rp np vx vy vz
    am_star_zero am_star_one am_star_zero eo oe (am_zero_right w rs) gg (zero g).1
  obtain ⟨γ,ac,pc⟩ := particle_metric_dual w kc ca cb cc eq pu rp np wx wy wz
    am_star_zero am_star_zero am_star_one oe oe (am_zero_right w rs) gg (zero g).1
  have uw := particle_metric_move ac (fun _ _ => Iff.rfl) ((am_cancel w np pc pb).mpr am_refl)
  have na : ¬ SameRow Q α o := fun h => nh ((am_zero w pa).mpr (.inr h))
  have nb : ¬ SameRow Q β o := fun h => (an_axis w neg).2 ((am_zero w pb).mpr (.inr h))
  have vv := particle_metric_motion w kc lp two three ck uv uv uu
  have bc := particle_metric_motion w kc lp two three ck uv vw ab
  have ba := particle_metric_motion w kc lp two three ck uv wu uw
  exact ⟨α,β,pa,pb,na,nb,uu,vv,particle_metric_motion w kc lp two three ck vw vw vv,
    ab,bc,particle_metric_motion w kc lp two three ck vw wu bc,
    uw,ba,particle_metric_motion w kc lp two three ck vw uv ba⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMetricMean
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

/-- The sum of the three columns has one common reading at the
    three probes. Their uniqueness test identifies the full section. -/
theorem particle_metric_mean (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (six : IntrinsicSum Q t t s) (lj : IntrinsicSum Q l s j) (rj : Aligned Q e j)
    (ca : QuadraticColumn Q e o K r x A') (cb : QuadraticColumn Q e o K r y B')
    (cc : QuadraticColumn Q e o K r z C') (pb : PowerSpace Q e o K r D')
    (ax : A' x l) (ay : A' y t) (az : A' z t)
    (bx : B' x t) (by' : B' y l) (bz : B' z t)
    (cx : C' x t) (cy : C' y t) (cz : C' z l)
    (dx : D' x e) (dy : D' y e) (dz : D' z e) :
    Equivalent (SectionAdd Q A' (SectionAdd Q B' C')) (SectionScale Q e o j D') := by
  obtain ⟨scale,add⟩ := (particle_power_space w kc lp r).2.1
  obtain ⟨a,lt⟩ := (an_group w).reversible.toProbeSum.total l t
  have ta := an_swap w (particle_regroup w lt six lj)
  have sum := add _ _ ca.1 (add _ _ cb.1 cc.1)
  have je := am_one_right w rj
  exact unique _ _ j j j sum (scale j _ rj pb)
    ⟨l,s,ax,⟨t,t,bx,cx,six⟩,lj⟩
    ⟨t,a,ay,⟨l,t,by',cy,lt⟩,ta⟩
    ⟨t,a,az,⟨t,l,bz,cz,an_swap w lt⟩,ta⟩
    ⟨e,dx,je⟩ ⟨e,dy,je⟩ ⟨e,dz,je⟩


/-- Pairing the summed column against any quadratic gives the
    adjoint of its cyclic sum, including when the mean vanishes. -/
theorem particle_metric_mean_sum (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ca : QuadraticColumn Q e o K r x A') (cb : QuadraticColumn Q e o K r y B')
    (cc : QuadraticColumn Q e o K r z C')
    (eq : Equivalent (SectionAdd Q A' (SectionAdd Q B' C')) (SectionScale Q e o j D'))
    (pi : PowerSpace Q e o K r I')
    (mean : CyclicMean Q e o t x y z I' b) (tb : am_mul Q e o t b u) :
    ∃ v, ColumnPair Q e o K r (SectionScale Q e o j D') I' v ∧ am_star Q e o u v := by
  obtain ⟨a,c,d,h,k,xa,yc,zd,cd,ah,bk⟩ := mean
  obtain ⟨m,_,am',_⟩ := am_star_total w (particle_section_aligned w kc pi.1 xa)
  obtain ⟨n,_,cn,_⟩ := am_star_total w (particle_section_aligned w kc pi.1 yc)
  obtain ⟨p,_,dp,_⟩ := am_star_total w (particle_section_aligned w kc pi.1 zd)
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨q,np⟩ := add n p
  obtain ⟨v,mq⟩ := add m q
  have pair := particle_metric_add (particle_metric_base ca xa am')
    (particle_metric_add (particle_metric_base cb yc cn) (particle_metric_base cc zd dp) np) mq
  have star := ap_star_add w am' (ap_star_add w cn dp cd np) ah mq
  exact ⟨v,particle_metric_move pair eq am_refl,
    am_star_move w star (am_congr w bk tb am_refl am_refl) am_refl⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMetricReading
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

/-- The orbit mean is six times the pairing against the mixed section.
    This also covers sections with vanishing cyclic sum. -/
theorem particle_metric_reading (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (six : IntrinsicSum Q t t s) (st : am_mul Q e o s t j)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (ca : QuadraticColumn Q e o K r x A') (cb : QuadraticColumn Q e o K r y B')
    (cc : QuadraticColumn Q e o K r z C')
    (eq : Equivalent (SectionAdd Q A' (SectionAdd Q B' C')) (SectionScale Q e o j D'))
    (pd : PowerSpace Q e o K r D') (pi : PowerSpace Q e o K r I')
    (pair : ColumnPair Q e o K r I' D' a) (mean : CyclicMean Q e o t x y z I' b) :
    am_mul Q e o s a b := by
  have cr := rc_succ (count_one w) two
  have tt := rc_self w (rc_succ cr three)
  have rt := am_star_axis w tt
  have jj := particle_grade_star_mul w (ap_star_add w tt tt six six) tt st st
  have rj := am_star_axis w jj
  obtain ⟨c,rev⟩ := all D' I' pd pi
  have ac := particle_metric_hermitian w kc lp two three pair rev
  obtain ⟨_,tb,_⟩ := am_total w rt b
  obtain ⟨_,sum,star⟩ := particle_metric_mean_sum w kc ca cb cc eq pi mean tb
  obtain ⟨_,jc,_⟩ := am_total w rj c
  have same := particle_metric_single w kc lp two three all pi (particle_metric_scale rev jc) sum
  obtain ⟨_,ja,_⟩ := am_total w rj a
  have agree := am_star_congr w (am_star_rev w (particle_grade_star_mul w jj ac ja jc))
    (am_star_rev w star) same
  obtain ⟨_,sa,_⟩ := am_total w (ad_axis w st) a
  have tsa := particle_reassociate w (aq_comm w st rt) sa ja
  exact am_move w sa am_refl am_refl ((am_cancel w (roc_live w cr three) tsa tb).mpr agree)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMetricAxis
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

/-- At the first probe the column is the sum of the common section
    with weight three and the first indicator with weight nine.
    Pairing this identity reads the adjoint of the probe value. -/
theorem particle_metric_axis (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (ph : PowerSpace Q e o K r H')
    (tt : am_mul Q e o t t p) (tl : IntrinsicSum Q p t l)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (ca : QuadraticColumn Q e o K r x A') (ax : A' x l) (ay : A' y t) (az : A' z t)
    (pu : PowerSpace Q e o K r U') (ux : U' x e) (uy : U' y o) (uz : U' z o)
    (pd : PowerSpace Q e o K r D') (dx : D' x e) (dy : D' y e) (dz : D' z e)
    (hu : ColumnPair Q e o K r U' H' a) (hd : ColumnPair Q e o K r D' H' m)
    (pa : am_mul Q e o p a b) (tm : am_mul Q e o t m n) (sum : IntrinsicSum Q b n c)
    (hx : H' x i) : am_star Q e o i c := by
  obtain ⟨scale,add⟩ := (particle_power_space w kc lp r).2.1
  have rt := ad_axis w tt
  have rp := am_closed w tt rt
  have ot := ((an_group w).reversible.toProbeSum.zero (ra_origin w) t).1
  have full := add _ _ (scale p _ rp pu) (scale t _ rt pd)
  have eq := unique _ _ l t t full ca.1
    ⟨p,t,⟨e,ux,am_one_right w rp⟩,⟨e,dx,am_one_right w rt⟩,tl⟩
    ⟨o,t,⟨o,uy,am_zero_right w rp⟩,⟨e,dy,am_one_right w rt⟩,ot⟩
    ⟨o,t,⟨o,uz,am_zero_right w rp⟩,⟨e,dz,am_one_right w rt⟩,ot⟩ ax ay az
  have pair := particle_metric_add (particle_metric_scale hu pa) (particle_metric_scale hd tm) sum
  obtain ⟨_,_,star,_⟩ := am_star_total w (particle_section_aligned w kc ph.1 hx)
  have same := particle_metric_single w kc lp two three all ph
    (particle_metric_base ca hx star) (particle_metric_move pair eq am_refl)
  exact am_star_move w star am_refl same


/-- Reversing the two pairings recovers the probe value itself. -/
theorem particle_metric_axis_value (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (ph : PowerSpace Q e o K r H')
    (tt : am_mul Q e o t t p) (tl : IntrinsicSum Q p t l)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (ca : QuadraticColumn Q e o K r x A') (ax : A' x l) (ay : A' y t) (az : A' z t)
    (pu : PowerSpace Q e o K r U') (ux : U' x e) (uy : U' y o) (uz : U' z o)
    (pd : PowerSpace Q e o K r D') (dx : D' x e) (dy : D' y e) (dz : D' z e)
    (hu : ColumnPair Q e o K r H' U' a) (hd : ColumnPair Q e o K r H' D' m)
    (pa : am_mul Q e o p a b) (tm : am_mul Q e o t m n) (sum : IntrinsicSum Q b n c) :
    H' x c := by
  obtain ⟨u,uh⟩ := all U' H' pu ph
  obtain ⟨v,dh⟩ := all D' H' pd ph
  have au := particle_metric_hermitian w kc lp two three hu uh
  have mv := particle_metric_hermitian w kc lp two three hd dh
  have ts := rc_self w (rc_succ (rc_succ (count_one w) two) three)
  have ps := particle_grade_star_mul w ts ts tt tt
  obtain ⟨d,pu',_⟩ := am_total w (ad_axis w pa) u
  obtain ⟨k,tv,_⟩ := am_total w (ad_axis w tm) v
  obtain ⟨_,dk⟩ := (an_group w).reversible.toProbeSum.total d k
  have star := ap_star_add w (particle_grade_star_mul w ps au pa pu')
    (particle_grade_star_mul w ts mv tm tv) sum dk
  obtain ⟨_,hx⟩ := (particle_span w kc two three ph.1 x).1
  have other := particle_metric_axis w kc lp two three all ph tt tl unique ca ax ay az
    pu ux uy uz pd dx dy dz uh dh pu' tv dk hx
  exact particle_section_rows w kc ph.1 hx
    (am_star_congr w (am_star_rev w other) (am_star_rev w star) am_refl)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMetricPositive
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

/-- A positively weighted scalar norm is a real square. Its vanishing
    forces the original reading to vanish. -/
theorem particle_metric_weighted (w : rw_marked Q e o f M D₀ P)
    (pp : ro_positive Q e o p) (sa : am_star Q e o a A)
    (pa : am_mul Q e o p a d) (da : am_mul Q e o d A u) :
    ro_real_square Q e o u ∧ (SameRow Q u o → SameRow Q a o) := by
  obtain ⟨i,aa,_⟩ := am_total w (am_star_axis w sa) A
  have diag := hs_pair_product w (am_star_rev w sa) aa
  have pi := particle_reassociate w pa aa da
  exact ⟨ro_product w pp.1 (ro_diag w diag) pi,fun uo =>
    (ah_anisotropic w diag).mp (((am_zero w pi).mp uo).resolve_left pp.2)⟩


/-- Split a single paired reading into its own weighted norm and
    its contribution from the common sum. -/
theorem particle_metric_split (w : rw_marked Q e o f M D₀ P)
    (pp : ro_positive Q e o p) (sa : am_star Q e o a A)
    (pa : am_mul Q e o p a d) (dn : IntrinsicSum Q d n x) (xa : am_mul Q e o x A u) :
    ∃ i j, IntrinsicSum Q i j u ∧ am_mul Q e o n A j ∧
      ro_real_square Q e o i ∧ (SameRow Q i o → SameRow Q a o) := by
  have rd := am_closed w pa (am_star_axis w sa)
  obtain ⟨i,da,_⟩ := am_total w rd A
  obtain ⟨j,na,_⟩ := am_total w (az_diff_axis w rd (ad_axis w xa) dn) A
  exact ⟨i,j,ad_right w (an_group w) dn da na xa,na,particle_metric_weighted w pp sa pa da⟩


/-- The three common contributions combine to the weighted norm of
    the sum. The three individual norms force every input to vanish
    when the whole pairing vanishes. -/
theorem particle_metric_positive (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (tt : am_mul Q e o t t p)
    (sa : am_star Q e o a A) (sb : am_star Q e o b B) (sc : am_star Q e o c C)
    (bc : IntrinsicSum Q b c i) (sum : IntrinsicSum Q a i m)
    (tm : am_mul Q e o t m n)
    (pa : am_mul Q e o p a d) (pb : am_mul Q e o p b h) (pc : am_mul Q e o p c k)
    (dn : IntrinsicSum Q d n x) (hn : IntrinsicSum Q h n y) (kn : IntrinsicSum Q k n z)
    (xa : am_mul Q e o x A u) (yb : am_mul Q e o y B v) (zc : am_mul Q e o z C l)
    (vl : IntrinsicSum Q v l q) (all : IntrinsicSum Q u q s) :
    ro_real_square Q e o s ∧
      (SameRow Q s o → SameRow Q a o ∧ SameRow Q b o ∧ SameRow Q c o) := by
  have cr := rc_succ (count_one w) two
  have pt : ro_positive Q e o t :=
    ⟨roc_nonnegative w (rc_succ cr three),roc_live w cr three⟩
  have pp : ro_positive Q e o p :=
    ⟨ro_product w pt.1 pt.1 tt,aq_live w tt pt.2 pt.2⟩
  obtain ⟨a₁,a₂,aa,na,ra,za⟩ := particle_metric_split w pp sa pa dn xa
  obtain ⟨b₁,b₂,bb,nb,rb,zb⟩ := particle_metric_split w pp sb pb hn yb
  obtain ⟨c₁,c₂,cc,nc,rc,zc'⟩ := particle_metric_split w pp sc pc kn zc
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨I,bc'⟩ := add B C
  obtain ⟨N,sum'⟩ := add A I
  have sm := ap_star_add w sa (ap_star_add w sb sc bc bc') sum sum'
  obtain ⟨i₁,first⟩ := add b₁ c₁
  obtain ⟨i₂,second⟩ := add b₂ c₂
  obtain ⟨m₁,own⟩ := add a₁ i₁
  obtain ⟨m₂,common⟩ := add a₂ i₂
  have whole := raq_medial w aa (raq_medial w bb cc first second vl) own common all
  have nm := particle_merge w sum' na (particle_merge w bc' nb nc second) common
  have shared := (particle_metric_weighted w pt sm tm nm).1
  have pair := ro_add w rb rc first
  have separate := ro_add w ra pair own
  refine ⟨ro_add w separate shared whole,?_⟩
  intro so
  have mo := (ro_proper w separate shared ((ag_rows w am_refl am_refl so).mp whole)).1
  obtain ⟨ao,io⟩ := ro_proper w ra pair ((ag_rows w am_refl am_refl mo).mp own)
  obtain ⟨bo,co⟩ := ro_proper w rb rc ((ag_rows w am_refl am_refl io).mp first)
  exact ⟨za ao,zb bo,zc' co⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMetricDefinite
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

/-- If all three coefficients vanish then the section is zero
    everywhere. -/
theorem particle_metric_blank (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (ph : PowerSpace Q e o K r H') (hx : H' x o) (hy : H' y o) (hz : H' z o) :
    ∀ u, H' u o := by
  have zero := (particle_power_space w kc lp r).2.1.1 o H' (am_null w) ph
  have eq := unique _ _ o o o ph zero hx hy hz
    ⟨o,hx,am_zero_left⟩ ⟨o,hy,am_zero_left⟩ ⟨o,hz,am_zero_left⟩
  intro u
  obtain ⟨a,ua⟩ := (particle_span w kc two three ph.1 u).1
  exact (eq u o).mpr ⟨a,ua,am_zero_left⟩


/-- Positivity follows from reproduction. Each probe reads a common
    contribution plus the positive multiple of one pairing. -/
theorem particle_metric_definite (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (tt : am_mul Q e o t t p) (tl : IntrinsicSum Q p t l)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (ca : QuadraticColumn Q e o K r x A') (cb : QuadraticColumn Q e o K r y B')
    (cc : QuadraticColumn Q e o K r z C')
    (ax : A' x l) (ay : A' y t) (az : A' z t)
    (bx : B' x t) (by' : B' y l) (bz : B' z t)
    (cx : C' x t) (cy : C' y t) (cz : C' z l)
    (pu : PowerSpace Q e o K r U') (pv : PowerSpace Q e o K r V') (pw : PowerSpace Q e o K r W')
    (ux : U' x e) (uy : U' y o) (uz : U' z o) (vx : V' x o) (vy : V' y e) (vz : V' z o)
    (wx : W' x o) (wy : W' y o) (wz : W' z e)
    (pd : PowerSpace Q e o K r D') (dx : D' x e) (dy : D' y e) (dz : D' z e)
    (total : Equivalent (SectionAdd Q U' (SectionAdd Q V' W')) D')
    (synth : ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      let H' := SectionAdd Q (SectionScale Q e o a U')
        (SectionAdd Q (SectionScale Q e o b V') (SectionScale Q e o c W'))
      PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
      ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J') :
    ∀ H', PowerSpace Q e o K r H' →
      ∃ a, ColumnPair Q e o K r H' H' a ∧ ro_real_square Q e o a ∧
        (SameRow Q a o ↔ ∀ x, H' x o) := by
  intro H' ph
  obtain ⟨m,hd⟩ := all H' D' ph pd
  have vs := (particle_power_space w kc lp r).2.1.2 V' W' pv pw
  have rev : Equivalent D' (SectionAdd Q U' (SectionAdd Q V' W')) :=
    fun x z => (total x z).symm
  obtain ⟨a,i,hu,hi,sum⟩ := particle_metric_right_sum w kc pu.1 vs.1 (particle_metric_right_move rev hd)
  obtain ⟨b,c,hv,hw,bc⟩ := particle_metric_right_sum w kc pv.1 pw.1 hi
  obtain ⟨A,uh⟩ := all U' H' pu ph
  obtain ⟨B,vh⟩ := all V' H' pv ph
  obtain ⟨C,wh⟩ := all W' H' pw ph
  have sa := particle_metric_hermitian w kc lp two three hu uh
  have sb := particle_metric_hermitian w kc lp two three hv vh
  have sc := particle_metric_hermitian w kc lp two three hw wh
  have rt := ad_axis w tt
  have rp := am_closed w tt rt
  obtain ⟨n,tm,_⟩ := am_total w rt m
  obtain ⟨d,pa,_⟩ := am_total w rp a
  obtain ⟨h,pb,_⟩ := am_total w rp b
  obtain ⟨k,pc,_⟩ := am_total w rp c
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨X₁,dn⟩ := add d n
  obtain ⟨Y,hn⟩ := add h n
  obtain ⟨Z,kn⟩ := add k n
  have hx := particle_metric_axis_value w kc lp two three all ph tt tl unique
    ca ax ay az pu ux uy uz pd dx dy dz hu hd pa tm dn
  have hy := particle_metric_axis_value w kc lp two three all ph tt tl
    (x:=y) (y:=z) (z:=x)
    (fun H J a b c h j ha hb hc ja jb jc => unique H J c a b h j hc ha hb jc ja jb)
    cb by' bz bx pv vy vz vx pd dy dz dx hv hd pb tm hn
  have hz := particle_metric_axis_value w kc lp two three all ph tt tl
    (x:=z) (y:=x) (z:=y)
    (fun H J a b c h j ha hb hc ja jb jc => unique H J b c a h j hb hc ha jb jc ja)
    cc cz cx cy pw wz wx wy pd dz dx dy hw hd pc tm kn
  obtain ⟨u,xa,_⟩ := am_total w (particle_section_aligned w kc ph.1 hx) A
  obtain ⟨v,yb,_⟩ := am_total w (particle_section_aligned w kc ph.1 hy) B
  obtain ⟨q,zc,_⟩ := am_total w (particle_section_aligned w kc ph.1 hz) C
  obtain ⟨l,vq⟩ := add v q
  obtain ⟨s,us⟩ := add u l
  have ss := particle_metric_expansion w kc two three ph hx hy hz synth uh vh wh xa yb zc vq us
  obtain ⟨pos,none⟩ := particle_metric_positive w two three tt sa sb sc bc sum tm pa pb pc dn hn kn xa yb zc vq us
  refine ⟨s,ss,pos,?_,?_⟩
  · intro so
    obtain ⟨ao,bo,co⟩ := none so
    have io := am_trans (am_rev ((rc_add_zero w co).mp bc)) bo
    have mo := am_trans (am_rev ((rc_add_zero w io).mp sum)) ao
    have no := (am_zero w tm).mpr (.inr mo)
    have xo := am_trans (am_rev ((rc_add_zero w no).mp dn)) ((am_zero w pa).mpr (.inr ao))
    have yo := am_trans (am_rev ((rc_add_zero w no).mp hn)) ((am_zero w pb).mpr (.inr bo))
    have zo := am_trans (am_rev ((rc_add_zero w no).mp kn)) ((am_zero w pc).mpr (.inr co))
    exact particle_metric_blank w kc lp two three unique ph
      (particle_section_rows w kc ph.1 hx xo) (particle_section_rows w kc ph.1 hy yo)
      (particle_section_rows w kc ph.1 hz zo)
  intro blank
  exact particle_metric_single w kc lp two three all ph ss
    ((particle_metric_separation w kc lp two three all ph).mpr blank H' ph)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMetricGroup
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

/-- Compute the nine entries in the same frame that supplies
    totality, positivity and the cycle-invariant reading. -/
theorem particle_metric_group (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o)
    (xx : ap_value Q e o x x r) (yy : ap_value Q e o y y r) (zz : ap_value Q e o z z r)
    (xy : ap_value Q e o x y e) (yx : ap_value Q e o y x e) (xz : ap_value Q e o x z e)
    (zx : ap_value Q e o z x e) (yz : ap_value Q e o y z g) (zy : ap_value Q e o z y g)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (pu : PowerSpace Q e o K r U') (pv : PowerSpace Q e o K r V') (pw : PowerSpace Q e o K r W')
    (ux : U' x e) (uy : U' y o) (uz : U' z o) (vx : V' x o) (vy : V' y e) (vz : V' z o)
    (wx : W' x o) (wy : W' y o) (wz : W' z e)
    (pd : PowerSpace Q e o K r D') (dx : D' x e) (dy : D' y e) (dz : D' z e)
    (total : Equivalent (SectionAdd Q U' (SectionAdd Q V' W')) D')
    (ck : TableAction K R') (cl : TableAction L R')
    (uv : SectionMove R' U' V') (vw : SectionMove R' V' W') (wu : SectionMove R' W' U')
    (synth : ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      let H' := SectionAdd Q (SectionScale Q e o a U')
        (SectionAdd Q (SectionScale Q e o b V') (SectionScale Q e o c W'))
      PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
      ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J') :
    ((∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a) ∧
    (∀ H' I' a b, PowerSpace Q e o K r I' →
      ColumnPair Q e o K r H' I' a → ColumnPair Q e o K r H' I' b → SameRow Q a b) ∧
    (∀ y, ∃ C', QuadraticColumn Q e o K r y C' ∧
      (∀ J', QuadraticColumn Q e o K r y J' → Equivalent C' J') ∧
      ∀ H' a, PowerSpace Q e o K r H' → (ColumnPair Q e o K r H' C' a ↔ H' y a)) ∧
    (∀ H' I' a b, ColumnPair Q e o K r H' I' a → ColumnPair Q e o K r I' H' b →
      am_star Q e o a b) ∧
    (∀ T' H' I' F' G' a, TableAction K T' → SectionMove T' H' F' → SectionMove T' I' G' →
      ColumnPair Q e o K r H' I' a → ColumnPair Q e o K r F' G' a) ∧
    (∀ H', PowerSpace Q e o K r H' →
      ((∀ I', PowerSpace Q e o K r I' → ColumnPair Q e o K r H' I' o) ↔ ∀ x, H' x o)) ∧
    (∀ I' (F : (X → X → Prop) → X → Prop), PowerSpace Q e o K r I' →
      (∀ y C' b c, QuadraticColumn Q e o K r y C' → I' y b → am_star Q e o b c → F C' c) →
      (∀ H' s a b, PowerSpace Q e o K r H' → F H' a → am_mul Q e o s a b →
        F (SectionScale Q e o s H') b) →
      (∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
        F H' a → F J' b → IntrinsicSum Q a b c → F (SectionAdd Q H' J') c) →
      (∀ H' J' a b, PowerSpace Q e o K r H' → F H' a → Equivalent H' J' → SameRow Q a b →
        F J' b) →
      (∀ H' a b, PowerSpace Q e o K r H' → F H' a → F H' b → SameRow Q a b) →
      ∀ H' a, PowerSpace Q e o K r H' → (F H' a ↔ ColumnPair Q e o K r H' I' a))) ∧
    (∀ H', PowerSpace Q e o K r H' →
      ∃ a, ColumnPair Q e o K r H' H' a ∧ ro_real_square Q e o a ∧
        (SameRow Q a o ↔ ∀ x, H' x o)) ∧
    (¬ ColumnPair Q e o K r U' V' o ∧ ¬ ColumnPair Q e o K r V' W' o ∧
      ¬ ColumnPair Q e o K r W' U' o) ∧
    ∃ s j p h, IntrinsicSum Q t t s ∧ am_mul Q e o s t j ∧ am_mul Q e o j t p ∧
      IntrinsicSum Q k e h ∧ ¬ SameRow Q p o ∧
      (∀ H' a b, PowerSpace Q e o K r H' → ColumnPair Q e o K r H' D' a →
        CyclicMean Q e o t x y z H' b → am_mul Q e o s a b) ∧
      (∃ α β, am_mul Q e o p α h ∧ am_mul Q e o p β g ∧
      ¬ SameRow Q α o ∧ ¬ SameRow Q β o ∧
      ColumnPair Q e o K r U' U' α ∧ ColumnPair Q e o K r V' V' α ∧
      ColumnPair Q e o K r W' W' α ∧
      ColumnPair Q e o K r U' V' β ∧ ColumnPair Q e o K r V' W' β ∧
      ColumnPair Q e o K r W' U' β ∧
      ColumnPair Q e o K r U' W' β ∧ ColumnPair Q e o K r V' U' β ∧
      ColumnPair Q e o K r W' V' β) := by
  obtain ⟨A',ca,_⟩ := particle_metric_column w kc two three x
  obtain ⟨B',cb,_⟩ := particle_metric_column w kc two three y
  obtain ⟨C',cc,_⟩ := particle_metric_column w kc two three z
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  obtain ⟨l,twelve,_⟩ := am_total w rt k
  obtain ⟨s,six⟩ := (an_group w).reversible.toProbeSum.total t t
  obtain ⟨rr,j,u,v,p,h,lj,st,sl,sum,jv,np,rp,sg,ke,nh,jt⟩ :=
    particle_metric_numbers w two three four twelve six neg
  have rs := an_sum_axis w rt rt six
  have gg := sign_mul w neg (an_swap w neg)
  have te := am_one_right w rt
  have ax := particle_metric_value w kc two three ca xx rr twelve
  have ay := particle_metric_value w kc two three ca yx am_one_left te
  have az := particle_metric_value w kc two three ca zx am_one_left te
  have bx := particle_metric_value w kc two three cb xy am_one_left te
  have by' := particle_metric_value w kc two three cb yy rr twelve
  have bz := particle_metric_value w kc two three cb zy gg te
  have cx := particle_metric_value w kc two three cc xz am_one_left te
  have cy := particle_metric_value w kc two three cc yz gg te
  have cz := particle_metric_value w kc two three cc zz rr twelve
  have eq := particle_metric_lift w kc lp unique six lj st sl sum jv neg rs rp
    ca.1 cb.1 cc.1 pu ax ay az bx by' bz cx cy cz ux uy uz
  have live : ∀ I', PowerSpace Q e o K r I' → ∃ a, ColumnPair Q e o K r U' I' a :=
    fun _ => particle_metric_live w kc two three ca cb cc eq pu rp np rs neg
  have all := particle_metric_full w kc lp two three ck cl uv vw live synth
  have table := particle_metric_table w kc lp two three ca cb cc eq pu rp np rs neg sg nh
    ux uy uz vx vy vz wx wy wz ck uv vw wu
  have mean := particle_metric_mean w kc lp unique six lj (am_closed w st rt) ca cb cc pd
    ax ay az bx by' bz cx cy cz dx dy dz
  obtain ⟨i,tt,_⟩ := am_total w rt t
  have tl := ag_distrib w four tt te twelve
  have pos := particle_metric_definite w kc lp two three all tt tl unique ca cb cc
    ax ay az bx by' bz cx cy cz pu pv pw ux uy uz vx vy vz wx wy wz pd dx dy dz total synth
  refine ⟨particle_metric_laws w kc lp two three all,pos,?_,s,j,p,h,six,st,jt,ke,np,
    fun _ _ _ ph => particle_metric_reading w kc lp two three six st all ca cb cc mean pd ph,table⟩
  obtain ⟨_,_,_,_,_,nb,_,_,_,uv',vw',wu',_⟩ := table
  exact ⟨fun zero => nb (particle_metric_single w kc lp two three all pv uv' zero),
    fun zero => nb (particle_metric_single w kc lp two three all pw vw' zero),
    fun zero => nb (particle_metric_single w kc lp two three all pu wu' zero)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMetricWeights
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

/-- The column at the label of a primitive reading transforms
    with the square of that reading's gain. -/
theorem particle_metric_gain (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (label : ∀ x c, F' x c ↔ ap_value Q e o x y c)
    (col : QuadraticColumn Q e o K r y H')
    (gain : MotionGain Q e o R' F' a) (aa : am_mul Q e o a a m) :
    MotionGain Q e o R' H' m := by
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  intro u v i j uv hu hv
  obtain ⟨b,uy,_⟩ := ap_total w u y
  obtain ⟨c,vy,_⟩ := ap_total w v y
  have ab := gain u v b c uv ((label u b).mpr uy) ((label v c).mpr vy)
  obtain ⟨p,bb,_⟩ := am_total w uy.1 b
  obtain ⟨q,cc,_⟩ := am_total w vy.1 c
  obtain ⟨_,tp,_⟩ := am_total w rt p
  obtain ⟨_,tq,_⟩ := am_total w rt q
  have first := particle_metric_value w kc two three col uy bb tp
  have second := particle_metric_value w kc two three col vy cc tq
  exact am_move w (raq_cross w tp (aq_quad w ab ab aa bb cc) tq) am_refl
    (particle_section_single w kc two three col.1.1 first hu)
    (particle_section_single w kc two three col.1.1 second hv)


/-- In the same frame the two endpoint columns and the mixed
    product are pairwise perpendicular. The complementary motion
    preserves their individual lines. -/
theorem particle_metric_weights (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (pb : PowerSpace Q e o K r B') (fg : SectionProduct Q e o F' G' B')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (mean : ∀ c, ColumnPair Q e o K r B' B' c → am_mul Q e o s c e) :
    ∃ I' J' c, QuadraticColumn Q e o K r e I' ∧ QuadraticColumn Q e o K r f J' ∧
      MotionGain Q e o R' I' m ∧ MotionGain Q e o R' J' n ∧
      ColumnPair Q e o K r I' I' t ∧ ColumnPair Q e o K r J' J' t ∧
      ColumnPair Q e o K r B' B' c ∧ am_mul Q e o s c e ∧
      ColumnPair Q e o K r I' J' o ∧ ColumnPair Q e o K r J' I' o ∧
      ColumnPair Q e o K r I' B' o ∧ ColumnPair Q e o K r B' I' o ∧
      ColumnPair Q e o K r J' B' o ∧ ColumnPair Q e o K r B' J' o := by
  obtain ⟨I',ci,_⟩ := particle_metric_column w kc two three e
  obtain ⟨J',cj,_⟩ := particle_metric_column w kc two three f
  obtain ⟨c,bc⟩ := all B' B' pb pb
  have tt := rc_self w (rc_succ (rc_succ (count_one w) two) three)
  have rt := am_star_axis w tt
  obtain ⟨_,ee,ff,ef⟩ := particle_primitive_basis w
  have fe := ap_swap w ef am_star_zero
  have ti := particle_metric_value w kc two three ci ee am_one_left (am_one_right w rt)
  have tj := particle_metric_value w kc two three cj ff am_one_left (am_one_right w rt)
  have fi := particle_metric_value w kc two three ci fe am_zero_left (am_zero_right w rt)
  have ej := particle_metric_value w kc two three cj ef am_zero_left (am_zero_right w rt)
  obtain ⟨u,bu⟩ := (particle_span w kc two three pb.1 e).1
  obtain ⟨v,bv⟩ := (particle_span w kc two three pb.1 f).1
  have eu := fg e e o u ((first e e).mpr ee) ((second e o).mpr ef) bu
  have fv := fg f o e v ((first f o).mpr fe) ((second f e).mpr ff) bv
  have be := particle_section_rows w kc pb.1 bu (am_congr w eu am_one_left am_refl am_refl)
  have bf := particle_section_rows w kc pb.1 bv (am_congr w fv am_zero_left am_refl am_refl)
  have rev : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ColumnPair Q e o K r H' I' o → ColumnPair Q e o K r I' H' o := by
    intro H' I' ph pi hi
    obtain ⟨d,ih⟩ := all I' H' pi ph
    have star := particle_metric_hermitian w kc lp two three hi ih
    exact particle_metric_move ih (fun _ _ => Iff.rfl) (am_star_congr w star am_star_zero am_refl)
  have ib := particle_metric_base ci be am_star_zero
  have jb := particle_metric_base cj bf am_star_zero
  exact ⟨I',J',c,ci,cj,particle_metric_gain w kc two three first ci fr aa,
    particle_metric_gain w kc two three second cj gr bb,particle_metric_base ci ti tt,
    particle_metric_base cj tj tt,bc,mean c bc,particle_metric_base ci ej am_star_zero,
    particle_metric_base cj fi am_star_zero,ib,rev I' B' ci.1 pb ib,jb,rev J' B' cj.1 pb jb⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMetricPoints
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

/-- Resolve against the point with two unit readings. The two gains
    add to one. Preservation gives the other diagonal entries and
    the sum of the two images fixes their remaining comparisons. -/
theorem particle_metric_points (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (neg : IntrinsicSum Q e g o)
    (pair : PairResolution Q e o F' G') (fx : F' x e) (gx : G' x e)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (ph : SixthPair Q e o a b) (xy : R' x y) (xz : S' x z) :
    ap_value Q e o x x r ∧ ap_value Q e o y y r ∧ ap_value Q e o z z r ∧
    ap_value Q e o x y e ∧ ap_value Q e o y x e ∧ ap_value Q e o x z e ∧
    ap_value Q e o z x e ∧ ap_value Q e o y z g ∧ ap_value Q e o z y g := by
  have law := an_group w
  have read : ∀ u p q d, F' u p → G' u q → IntrinsicSum Q p q d → ap_value Q e o u x d := by
    intro u p q d fu gu sum
    obtain ⟨i,j,v,t,k,ei,ej,pv,qt,vt,out⟩ := pair.2.2 u x p q e e fu gu fx gx
    have vp := am_congr w pv (am_one_right w (ad_axis w pv)) am_refl
      (am_star_congr w ei am_star_one am_refl)
    have tq := am_congr w qt (am_one_right w (ad_axis w qt)) am_refl
      (am_star_congr w ej am_star_one am_refl)
    exact ap_compat w out am_refl am_refl (law.single ((ag_rows w vp tq am_refl).mp vt) sum)
  have xx := read x e e r fx gx two
  have yy := (hs_action_linear w kc lp ck).1 xy xy xx
  have zz := (hs_action_linear w kc lp dk).1 xz xz xx
  obtain ⟨c,fc⟩ := pair.1.1 y
  obtain ⟨d,gd⟩ := pair.2.1.1 y
  have fy := pair.1.2 y c a fc (am_congr w (fr x y e c xy fx fc)
    (am_one_right w (ad_axis w ph.2.2)) am_refl am_refl)
  have gy := pair.2.1.2 y d b gd (am_congr w (gr x y e d xy gx gd)
    (am_one_right w ph.1) am_refl am_refl)
  have yx := read y a b e fy gy ph.2.1
  have first := ap_swap w yx am_star_one
  have rest : ∀ t i j k, ap_value Q e o y t i → ap_value Q e o x t j →
      IntrinsicSum Q i k j → ap_value Q e o z t k := by
    intro t i j k yt xt ik
    obtain ⟨p,zt,_⟩ := ap_total w z t
    obtain ⟨u,ip⟩ := law.reversible.toProbeSum.total i p
    have uj := ap_unique w (ap_add w yt zt (back x y z xy xz) ip) xt
    exact ap_compat w zt am_refl am_refl (law.cancel ip ik uj)
  have zx := rest x e r e yx xx two
  have rg := defect_assoc w two neg (law.reversible.toProbeSum.zero (ra_origin w) e).2
  have zy := rest y r e g yy first rg
  exact ⟨xx,yy,zz,first,yx,ap_swap w zx am_star_one,zx,ap_swap w zy (an_self w neg),zy⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMetricFrame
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

/-- Keep the unit, both motions and both first factors fixed throughout
    the inverse measurement and the metric comparison. -/
theorem particle_metric_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (tp : am_mul Q e o t p r) (tl : am_mul Q e o t l g)
    (rl : Aligned Q e l) (gap : IntrinsicSum Q e l p)
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n)
    (td : am_mul Q e o t d e) (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (mn : IntrinsicSum Q m n g) (mm : am_mul Q e o m m n) (nn : am_mul Q e o n n m)
    (prod : am_mul Q e o m n e) (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) (diff : ¬ SameRow Q m n) :
    ∃ x y z F' G' A' B' R' S',
      PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
      (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
      (PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e) ∧
      (PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e) ∧
      PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧
      SplitMotion Q K B' R' ∧ SplitMotion Q K B' S' ∧ TableAction L R' ∧ TableAction L S' ∧
      (∀ T', SplitMotion Q K B' T' → Equivalent T' R' ∨ Equivalent T' S') ∧
      R' x y ∧ S' x z ∧ (∀ u v, R' u v ↔ S' v u) ∧
      MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
      MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a ∧
      BlockTwo Q e o f x e e e o ∧ BlockTwo Q e o f y m e n o ∧ BlockTwo Q e o f z n e m o ∧
      (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
      (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l) ∧
      (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
      (∃ Φ, ProductReading Q e o K L Φ ∧
          (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
        (∀ Φ, ProductReading Q e o K L Φ →
          (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
          (∀ z, Φ e o z ↔ SameRow Q z l) ∧ (∀ z, Φ e e z ↔ SameRow Q z p) ∧
          (∀ z, Φ t e z ↔ SameRow Q z o) ∧ (∀ z, Φ t r z ↔ SameRow Q z e)) ∧
      (∀ Φ Ψ, AreaProduct Q e o f Φ F' → AreaProduct Q e o f Ψ G' →
        ∀ T', (TableAction K T' ∧ JointGain Q e o T' Φ e ∧ JointGain Q e o T' Ψ e) ↔
          (TableAction K T' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove T' H' H')) ∧
      (∀ T', (TableAction K T' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove T' H' H') ↔
        Equivalent T' (am_mul Q e o e) ∨ Equivalent T' (am_mul Q e o m) ∨
          Equivalent T' (am_mul Q e o n)) ∧
      (∀ Φ, Coupling Q e o t K Φ ↔
          (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
          (∀ x, PowerSpace Q e o K r (Φ x))) ∧
      let resolution := fun (i : X) (F' : X → X → Prop) =>
        let reads := fun Φ : X → X → X → Prop => Coupling Q e o t K Φ ∧
          ∀ y, AxisWeight Q e o K L i (fun v z => Φ v y z)
        (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
          ∃ Φ, reads Φ ∧ Φ x x a ∧ Φ x y b ∧ Φ x z c ∧
            ∀ Ψ, reads Ψ → Ψ x x a → Ψ x y b → Ψ x z c → ∀ u, Equivalent (Φ u) (Ψ u)) ∧
        (∀ H', PowerSpace Q e o K r H' → reads (OuterReading Q e o F' H') ∧
          Equivalent (OuterReading Q e o F' H' x) H') ∧
        (∀ Φ, reads Φ → ∀ u, Equivalent (Φ u) (OuterReading Q e o F' (Φ x) u))
      resolution o F' ∧ resolution e G' ∧
      CycleReading Q e o K r R' B' (CyclicMean Q e o t x y z) ∧
      (∀ F, CycleReading Q e o K r R' B' F →
        (∀ H' a, PowerSpace Q e o K r H' → (F H' a ↔ CyclicMean Q e o t x y z H' a)) ∧
        ¬ (∀ T' H' I' a, TableAction K T' → TableAction L T' →
          PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
          SectionMove T' H' I' → F H' a → F I' a)) ∧
      (∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
        Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
        ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j) ∧
      (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        ∃ H', PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
          ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J') ∧
      (∀ H', PowerSpace Q e o K r H' →
        (SectionMove R' H' H' ↔ ∃ a, Aligned Q e a ∧ Equivalent H' (SectionScale Q e o a B'))) ∧
      (∃ U' V' W', PowerSpace Q e o K r U' ∧ PowerSpace Q e o K r V' ∧ PowerSpace Q e o K r W' ∧
        U' x e ∧ U' y o ∧ U' z o ∧ V' x o ∧ V' y e ∧ V' z o ∧ W' x o ∧ W' y o ∧ W' z e ∧
        CyclicMean Q e o t x y z U' d ∧ CyclicMean Q e o t x y z V' d ∧
        CyclicMean Q e o t x y z W' d ∧
        PlaneFit Q e o U' (BlockTwo Q e o f) d d d o ∧
        SectionMove R' U' V' ∧ SectionMove R' V' W' ∧ SectionMove R' W' U' ∧
        (¬ ∃ a, SectionRatio Q e o U' V' a) ∧ (¬ ∃ a, SectionRatio Q e o V' W' a) ∧
        (¬ ∃ a, SectionRatio Q e o W' U' a) ∧
        (¬ ∃ q, CensusGain Q e o K R' S' U' q) ∧
        (¬ ∃ q, CensusGain Q e o K R' S' V' q) ∧
        (¬ ∃ q, CensusGain Q e o K R' S' W' q) ∧
        Equivalent (SectionAdd Q U' (SectionAdd Q V' W')) B' ∧
        (∀ F' u v, R' u v → ∀ h j,
          (OuterReading Q e o F' U' h u j ↔ OuterReading Q e o F' V' h v j) ∧
          (OuterReading Q e o F' V' h u j ↔ OuterReading Q e o F' W' h v j) ∧
          (OuterReading Q e o F' W' h u j ↔ OuterReading Q e o F' U' h v j)) ∧
        (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
          let H' := SectionAdd Q (SectionScale Q e o a U')
            (SectionAdd Q (SectionScale Q e o b V') (SectionScale Q e o c W'))
          PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
          ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J') ∧
        ((∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
          ∃ a, ColumnPair Q e o K r H' I' a) ∧
        (∀ H' I' a b, PowerSpace Q e o K r I' →
          ColumnPair Q e o K r H' I' a → ColumnPair Q e o K r H' I' b → SameRow Q a b) ∧
        (∀ y, ∃ C', QuadraticColumn Q e o K r y C' ∧
          (∀ J', QuadraticColumn Q e o K r y J' → Equivalent C' J') ∧
          ∀ H' a, PowerSpace Q e o K r H' → (ColumnPair Q e o K r H' C' a ↔ H' y a)) ∧
        (∀ H' I' a b, ColumnPair Q e o K r H' I' a → ColumnPair Q e o K r I' H' b →
          am_star Q e o a b) ∧
        (∀ T' H' I' F' G' a, TableAction K T' → SectionMove T' H' F' → SectionMove T' I' G' →
          ColumnPair Q e o K r H' I' a → ColumnPair Q e o K r F' G' a) ∧
        (∀ H', PowerSpace Q e o K r H' →
          ((∀ I', PowerSpace Q e o K r I' → ColumnPair Q e o K r H' I' o) ↔ ∀ x, H' x o)) ∧
        (∀ I' (F : (X → X → Prop) → X → Prop), PowerSpace Q e o K r I' →
          (∀ y C' b c, QuadraticColumn Q e o K r y C' → I' y b → am_star Q e o b c → F C' c) →
          (∀ H' s a b, PowerSpace Q e o K r H' → F H' a → am_mul Q e o s a b →
            F (SectionScale Q e o s H') b) →
          (∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
            F H' a → F J' b → IntrinsicSum Q a b c → F (SectionAdd Q H' J') c) →
          (∀ H' J' a b, PowerSpace Q e o K r H' → F H' a → Equivalent H' J' → SameRow Q a b →
            F J' b) →
          (∀ H' a b, PowerSpace Q e o K r H' → F H' a → F H' b → SameRow Q a b) →
          ∀ H' a, PowerSpace Q e o K r H' → (F H' a ↔ ColumnPair Q e o K r H' I' a))) ∧
        (∀ H', PowerSpace Q e o K r H' →
          ∃ a, ColumnPair Q e o K r H' H' a ∧ ro_real_square Q e o a ∧
            (SameRow Q a o ↔ ∀ x, H' x o)) ∧
        (¬ ColumnPair Q e o K r U' V' o ∧ ¬ ColumnPair Q e o K r V' W' o ∧
          ¬ ColumnPair Q e o K r W' U' o) ∧
        ∃ s j p h, IntrinsicSum Q t t s ∧ am_mul Q e o s t j ∧ am_mul Q e o j t p ∧
          IntrinsicSum Q k e h ∧ ¬ SameRow Q p o ∧
          (∀ H' a b, PowerSpace Q e o K r H' → ColumnPair Q e o K r H' B' a →
            CyclicMean Q e o t x y z H' b → am_mul Q e o s a b) ∧
          (∃ I' J' c, QuadraticColumn Q e o K r e I' ∧ QuadraticColumn Q e o K r f J' ∧
            MotionGain Q e o R' I' m ∧ MotionGain Q e o R' J' n ∧
            ColumnPair Q e o K r I' I' t ∧ ColumnPair Q e o K r J' J' t ∧
            ColumnPair Q e o K r B' B' c ∧ am_mul Q e o s c e ∧
            ColumnPair Q e o K r I' J' o ∧ ColumnPair Q e o K r J' I' o ∧
            ColumnPair Q e o K r I' B' o ∧ ColumnPair Q e o K r B' I' o ∧
            ColumnPair Q e o K r J' B' o ∧ ColumnPair Q e o K r B' J' o) ∧
          (∃ α β, am_mul Q e o p α h ∧ am_mul Q e o p β g ∧
          ¬ SameRow Q α o ∧ ¬ SameRow Q β o ∧
          ColumnPair Q e o K r U' U' α ∧ ColumnPair Q e o K r V' V' α ∧
          ColumnPair Q e o K r W' W' α ∧
          ColumnPair Q e o K r U' V' β ∧ ColumnPair Q e o K r V' W' β ∧
          ColumnPair Q e o K r W' U' β ∧
          ColumnPair Q e o K r U' W' β ∧ ColumnPair Q e o K r V' U' β ∧
          ColumnPair Q e o K r W' V' β)) ∧
      ¬ PreservesDiagonal Q e o t K R' ∧ ¬ PreservesDiagonal Q e o t K S' := by
  obtain ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,center,actions,select,
    low,high,cycle,force,mixed,iso,fixed,
    ⟨U',V',W',pu,pv,pw,ux,uy,uz,vx,vy,vz,wx,wy,wz,cu,cv,cw,fit,uv,vw,wu,
      apart₁,apart₂,apart₃,no₁,no₂,no₃,total,transport,synth⟩,fail⟩ :=
    particle_cyclic_frame w kc lp two three four neg opp ph tp tl rl gap roots td aa bb mn mm nn prod me ne diff
  obtain ⟨xx,yy,zz,xy',yx,xz',zx,yz,zy⟩ := particle_metric_points w kc lp two neg pair
    hf.2.2 hg.2.2 test.1 dual.1 back fr gr ph xy xz
  have unique := particle_cyclic_unique w kc two three neg mn mm nn prod td row left right
  have bx := particle_line_unit_product w kc two three pb.1 fg hf.2.2 hg.2.2
  obtain ⟨laws,pos,apart,s,j,q,u,six,st,jt,ke,np,read,table⟩ :=
    particle_metric_group w kc lp two three four neg xx yy zz xy' yx xz' zx yz zy
    unique pu pv pw ux uy uz vx vy vz wx wy wz pb bx ((test.2.1 xy e).mp bx)
    ((dual.2.1 xz e).mp bx) total test.1 cl uv vw wu synth
  have axes := particle_metric_weights w kc lp two three first second pb fg fr gr aa bb laws.1
    (s:=s) (fun c val => read B' c e pb val cycle.1)
  exact ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,center,actions,select,
    low,high,cycle,force,mixed,iso,fixed,
    ⟨U',V',W',pu,pv,pw,ux,uy,uz,vx,vy,vz,wx,wy,wz,cu,cv,cw,fit,uv,vw,wu,
      apart₁,apart₂,apart₃,no₁,no₂,no₃,total,transport,synth,laws,pos,apart,
      s,j,q,u,six,st,jt,ke,np,read,axes,table⟩,fail⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMetricReturn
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

/-- At every admitted unit, derive the quadratic pairing and measure
    the cyclic responses common to both first weights. -/
theorem particle_metric_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=

      ∃ f r t k g h l p d, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      IntrinsicSum Q e g o ∧ IntrinsicSum Q r h o ∧
      am_mul Q e o t l g ∧ am_mul Q e o t p r ∧ IntrinsicSum Q e l p ∧
      am_mul Q e o t d e ∧ IntrinsicSum Q d l o ∧ IntrinsicSum Q d p e ∧
      ¬ SameRow Q p l ∧ (∃ c, IntrinsicSum Q l l c ∧ IntrinsicSum Q p c o) ∧
      (¬ ∃ a b, IntrinsicSum Q a a l ∧ IntrinsicSum Q a b p ∧ IntrinsicSum Q b b l) ∧
      PlaneFrame Q e o e e f ∧
      SharedAtom Q e o K L (PowerSpace Q e o K e) ∧ SharedAtom Q e o K L (PowerSpace Q e o K r) ∧
      (∀ F : (X → X → Prop) → X → Prop,
      (∀ H' a b, PowerSpace Q e o K r H' → F H' a → F H' b → SameRow Q a b) →
      (∀ H' s a b, PowerSpace Q e o K r H' → am_mul Q e o s a b → F H' a →
        F (SectionScale Q e o s H') b) →
      (∀ T' H' J' a, TableAction K T' → TableAction L T' →
        PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
        SectionMove T' H' J' → F H' a → F J' a) →
      ∀ H' a, PowerSpace Q e o K r H' → F H' a → SameRow Q a o) ∧
      (∃ a b, SixthPair Q e o a b) ∧
      ∀ a b, SixthPair Q e o a b →
        Critical Q e o a ∧ Critical Q e o b ∧
        (∃ z, IntrinsicSum Q b z a ∧ NormAt Q e o z t ∧
          ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L z I F R) ∧
        ∃ m n, am_mul Q e o a a m ∧ am_mul Q e o b b n ∧
        ¬ SameRow Q m e ∧ ¬ SameRow Q n e ∧ ¬ SameRow Q m n ∧
        am_mul Q e o m m n ∧ am_mul Q e o n n m ∧ am_mul Q e o m n e ∧
        (∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n) ∧
        ∃ x y z F' G' A' B' R' S',
          PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
          (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
          (PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e) ∧
          (PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e) ∧
          PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧
          SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧
          SplitMotion Q K B' R' ∧ SplitMotion Q K B' S' ∧ TableAction L R' ∧ TableAction L S' ∧
          (∀ T', SplitMotion Q K B' T' → Equivalent T' R' ∨ Equivalent T' S') ∧
          R' x y ∧ S' x z ∧ (∀ u v, R' u v ↔ S' v u) ∧
          MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
          MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a ∧
          BlockTwo Q e o f x e e e o ∧ BlockTwo Q e o f y m e n o ∧ BlockTwo Q e o f z n e m o ∧
          (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
          (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l) ∧
          (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
          (∃ Φ, ProductReading Q e o K L Φ ∧
              (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
              (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
            (∀ Φ, ProductReading Q e o K L Φ →
              (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
              (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
              (∀ z, Φ e o z ↔ SameRow Q z l) ∧ (∀ z, Φ e e z ↔ SameRow Q z p) ∧
              (∀ z, Φ t e z ↔ SameRow Q z o) ∧ (∀ z, Φ t r z ↔ SameRow Q z e)) ∧
          (∀ Φ Ψ, AreaProduct Q e o f Φ F' → AreaProduct Q e o f Ψ G' →
            ∀ T', (TableAction K T' ∧ JointGain Q e o T' Φ e ∧ JointGain Q e o T' Ψ e) ↔
              (TableAction K T' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove T' H' H')) ∧
          (∀ T', (TableAction K T' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove T' H' H') ↔
            Equivalent T' (am_mul Q e o e) ∨ Equivalent T' (am_mul Q e o m) ∨
              Equivalent T' (am_mul Q e o n)) ∧
          (∀ Φ, Coupling Q e o t K Φ ↔
              (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
              (∀ x, PowerSpace Q e o K r (Φ x))) ∧
          let resolution := fun (i : X) (F' : X → X → Prop) =>
            let reads := fun Φ : X → X → X → Prop => Coupling Q e o t K Φ ∧
              ∀ y, AxisWeight Q e o K L i (fun v z => Φ v y z)
            (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
              ∃ Φ, reads Φ ∧ Φ x x a ∧ Φ x y b ∧ Φ x z c ∧
                ∀ Ψ, reads Ψ → Ψ x x a → Ψ x y b → Ψ x z c → ∀ u, Equivalent (Φ u) (Ψ u)) ∧
            (∀ H', PowerSpace Q e o K r H' → reads (OuterReading Q e o F' H') ∧
              Equivalent (OuterReading Q e o F' H' x) H') ∧
            (∀ Φ, reads Φ → ∀ u, Equivalent (Φ u) (OuterReading Q e o F' (Φ x) u))
          resolution o F' ∧ resolution e G' ∧
          CycleReading Q e o K r R' B' (CyclicMean Q e o t x y z) ∧
          (∀ F, CycleReading Q e o K r R' B' F →
            (∀ H' a, PowerSpace Q e o K r H' → (F H' a ↔ CyclicMean Q e o t x y z H' a)) ∧
            ¬ (∀ T' H' I' a, TableAction K T' → TableAction L T' →
              PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
              SectionMove T' H' I' → F H' a → F I' a)) ∧
          (∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
            Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
            ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j) ∧
          (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
            ∃ H', PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
              ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J') ∧
          (∀ H', PowerSpace Q e o K r H' →
            (SectionMove R' H' H' ↔ ∃ a, Aligned Q e a ∧ Equivalent H' (SectionScale Q e o a B'))) ∧
          (∃ U' V' W', PowerSpace Q e o K r U' ∧ PowerSpace Q e o K r V' ∧ PowerSpace Q e o K r W' ∧
            U' x e ∧ U' y o ∧ U' z o ∧ V' x o ∧ V' y e ∧ V' z o ∧ W' x o ∧ W' y o ∧ W' z e ∧
            CyclicMean Q e o t x y z U' d ∧ CyclicMean Q e o t x y z V' d ∧
            CyclicMean Q e o t x y z W' d ∧
            PlaneFit Q e o U' (BlockTwo Q e o f) d d d o ∧
            SectionMove R' U' V' ∧ SectionMove R' V' W' ∧ SectionMove R' W' U' ∧
            (¬ ∃ a, SectionRatio Q e o U' V' a) ∧ (¬ ∃ a, SectionRatio Q e o V' W' a) ∧
            (¬ ∃ a, SectionRatio Q e o W' U' a) ∧
            (¬ ∃ q, CensusGain Q e o K R' S' U' q) ∧
            (¬ ∃ q, CensusGain Q e o K R' S' V' q) ∧
            (¬ ∃ q, CensusGain Q e o K R' S' W' q) ∧
            Equivalent (SectionAdd Q U' (SectionAdd Q V' W')) B' ∧
            (∀ F' u v, R' u v → ∀ h j,
              (OuterReading Q e o F' U' h u j ↔ OuterReading Q e o F' V' h v j) ∧
              (OuterReading Q e o F' V' h u j ↔ OuterReading Q e o F' W' h v j) ∧
              (OuterReading Q e o F' W' h u j ↔ OuterReading Q e o F' U' h v j)) ∧
            (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
              let H' := SectionAdd Q (SectionScale Q e o a U')
                (SectionAdd Q (SectionScale Q e o b V') (SectionScale Q e o c W'))
              PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
              ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J') ∧
            ((∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
              ∃ a, ColumnPair Q e o K r H' I' a) ∧
            (∀ H' I' a b, PowerSpace Q e o K r I' →
              ColumnPair Q e o K r H' I' a → ColumnPair Q e o K r H' I' b → SameRow Q a b) ∧
            (∀ y, ∃ C', QuadraticColumn Q e o K r y C' ∧
              (∀ J', QuadraticColumn Q e o K r y J' → Equivalent C' J') ∧
              ∀ H' a, PowerSpace Q e o K r H' → (ColumnPair Q e o K r H' C' a ↔ H' y a)) ∧
            (∀ H' I' a b, ColumnPair Q e o K r H' I' a → ColumnPair Q e o K r I' H' b →
              am_star Q e o a b) ∧
            (∀ T' H' I' F' G' a, TableAction K T' → SectionMove T' H' F' → SectionMove T' I' G' →
              ColumnPair Q e o K r H' I' a → ColumnPair Q e o K r F' G' a) ∧
            (∀ H', PowerSpace Q e o K r H' →
              ((∀ I', PowerSpace Q e o K r I' → ColumnPair Q e o K r H' I' o) ↔ ∀ x, H' x o)) ∧
            (∀ I' (F : (X → X → Prop) → X → Prop), PowerSpace Q e o K r I' →
              (∀ y C' b c, QuadraticColumn Q e o K r y C' → I' y b → am_star Q e o b c → F C' c) →
              (∀ H' s a b, PowerSpace Q e o K r H' → F H' a → am_mul Q e o s a b →
                F (SectionScale Q e o s H') b) →
              (∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
                F H' a → F J' b → IntrinsicSum Q a b c → F (SectionAdd Q H' J') c) →
              (∀ H' J' a b, PowerSpace Q e o K r H' → F H' a → Equivalent H' J' → SameRow Q a b →
                F J' b) →
              (∀ H' a b, PowerSpace Q e o K r H' → F H' a → F H' b → SameRow Q a b) →
              ∀ H' a, PowerSpace Q e o K r H' → (F H' a ↔ ColumnPair Q e o K r H' I' a))) ∧
            (∀ H', PowerSpace Q e o K r H' →
              ∃ a, ColumnPair Q e o K r H' H' a ∧ ro_real_square Q e o a ∧
                (SameRow Q a o ↔ ∀ x, H' x o)) ∧
            (¬ ColumnPair Q e o K r U' V' o ∧ ¬ ColumnPair Q e o K r V' W' o ∧
              ¬ ColumnPair Q e o K r W' U' o) ∧
            ∃ s j p h, IntrinsicSum Q t t s ∧ am_mul Q e o s t j ∧ am_mul Q e o j t p ∧
              IntrinsicSum Q k e h ∧ ¬ SameRow Q p o ∧
              (∀ H' a b, PowerSpace Q e o K r H' → ColumnPair Q e o K r H' B' a →
                CyclicMean Q e o t x y z H' b → am_mul Q e o s a b) ∧
              (∃ I' J' c, QuadraticColumn Q e o K r e I' ∧ QuadraticColumn Q e o K r f J' ∧
                MotionGain Q e o R' I' m ∧ MotionGain Q e o R' J' n ∧
                ColumnPair Q e o K r I' I' t ∧ ColumnPair Q e o K r J' J' t ∧
                ColumnPair Q e o K r B' B' c ∧ am_mul Q e o s c e ∧
                ColumnPair Q e o K r I' J' o ∧ ColumnPair Q e o K r J' I' o ∧
                ColumnPair Q e o K r I' B' o ∧ ColumnPair Q e o K r B' I' o ∧
                ColumnPair Q e o K r J' B' o ∧ ColumnPair Q e o K r B' J' o) ∧
              (∃ α β, am_mul Q e o p α h ∧ am_mul Q e o p β g ∧
              ¬ SameRow Q α o ∧ ¬ SameRow Q β o ∧
              ColumnPair Q e o K r U' U' α ∧ ColumnPair Q e o K r V' V' α ∧
              ColumnPair Q e o K r W' W' α ∧
              ColumnPair Q e o K r U' V' β ∧ ColumnPair Q e o K r V' W' β ∧
              ColumnPair Q e o K r W' U' β ∧
              ColumnPair Q e o K r U' W' β ∧ ColumnPair Q e o K r V' U' β ∧
              ColumnPair Q e o K r W' V' β)) ∧
          ¬ PreservesDiagonal Q e o t K R' ∧ ¬ PreservesDiagonal Q e o t K S'
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨t,three⟩ := add r e
  obtain ⟨k,four⟩ := add t e
  obtain ⟨g,neg⟩ := (an_group w).reversible.onto e o
  obtain ⟨h,opp⟩ := (an_group w).reversible.onto r o
  obtain ⟨d,p,l,td,tp,tl,dp,dl,diff,gap,sum,_⟩ := particle_third_balance w two three neg
  have rl := az_diff_axis w (ad_axis w (am_reverse w td)) (ad_axis w (am_zero_left (x:=e))) dl
  obtain ⟨_,lin,quad,_⟩ := particle_four_atoms w kc lp two three four
  refine ⟨f,r,t,k,g,h,l,p,d,two,three,four,neg,opp,tl,tp,gap,td,dl,dp,diff,sum,
    particle_composition_obstruction w two diff,particle_primitive_basis w,lin,quad,
    particle_cyclic_scalar w kc lp two,sixth_pair w,?_⟩
  intro a b ph
  obtain ⟨_,ca,cb,_⟩ := particle_factor_six w ph
  obtain ⟨z,bz,norm,_,graph⟩ := particle_factor_gap w kc lp two three ph
  obtain ⟨m,bm,aa,_⟩ := particle_trace_phase w ph neg
  obtain ⟨n,an,bb,_⟩ := particle_trace_phase w (sixth_reverse w ph) neg
  obtain ⟨me,ne,dist,mm,nn,mn,roots⟩ := particle_center_roots w ph aa bb
  obtain ⟨s,ms⟩ := add m n
  have mg := (ag_rows w am_refl am_refl
    (an_unique w (raq_neg_add w bm an (sixth_reverse w ph).2.1 ms) neg)).mp ms
  exact ⟨ca,cb,⟨z,bz,norm,graph⟩,m,n,aa,bb,me,ne,dist,mm,nn,mn,roots,
    particle_metric_frame w kc lp two three four neg opp ph tp tl rl gap roots td aa bb mg mm nn mn me ne dist⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTripodTest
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

/-- Test a starting section by its existing measurements. Use
    the unit mean to distinguish representatives on the same line.
    Neither an endpoint coefficient nor a desired angle parameter
    is supplied. -/
def CyclicAxis (Q : X → X → Prop) (e o r t : X) (K : X → X → X → Prop)
    (x y z : X) (R' T' H' : X → X → Prop) : Prop :=
  PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
    SectionMove T' H' H' ∧ (∃ V', SplitMotion Q K H' V') ∧
    ∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧ ColumnPair Q e o K r H' I' o

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTripodRead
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

/-- Recover the endpoint coefficients of an arbitrary quadratic. -/
theorem particle_tripod_ends (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ph : PowerSpace Q e o K r H')
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o) : H' e i ∧ H' f k := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have left : BlockTwo Q e o f e e o o o :=
    ⟨e,o,e,o,o,o,⟨am_unit,am_null w,o,am_zero_left,(zero e).2⟩,
      ⟨am_one_left,am_one_left,am_zero_left,am_one_left,am_zero_left,am_one_left,am_zero_left⟩,am_refl⟩
  have right : BlockTwo Q e o f f o o e o :=
    ⟨o,e,o,o,o,e,⟨am_null w,am_unit,f,am_one_left,(zero f).1⟩,
      ⟨am_zero_left,am_zero_left,am_one_left,am_zero_left,am_one_left,am_zero_left,am_one_left⟩,am_refl⟩
  exact ⟨particle_coupling_read w kc ph.1 fit left
    ⟨i,o,o,o,i,o,am_one_left,am_zero_left,am_zero_left,am_zero_left,(zero i).2,(zero o).1,(zero i).2⟩,
    particle_coupling_read w kc ph.1 fit right
    ⟨o,o,k,o,k,o,am_zero_left,am_zero_left,am_one_left,am_zero_left,(zero k).1,(zero o).1,(zero k).2⟩⟩


/-- Equal endpoint coefficients allow us to add the two squares
    before applying their common multiplier. -/
theorem particle_tripod_read (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ph : PowerSpace Q e o K r H') (rc : Aligned Q e c)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) c e c o)
    (point : BlockTwo Q e o f x i j k o)
    (ik : IntrinsicSum Q i k p) (cp : am_mul Q e o c p q) (sum : IntrinsicSum Q q j h) :
    H' x h := by
  obtain ⟨_,ci,_⟩ := am_total w rc i
  obtain ⟨_,ck,_⟩ := am_total w rc k
  have copy := point
  obtain ⟨_,_,_,_,_,_,_,terms,_⟩ := copy
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have ri := am_closed w terms.1 (ad_axis w terms.1)
  have rj := am_closed w terms.2.1 (ad_axis w terms.2.2.1)
  have rk := am_closed w terms.2.2.1 (ad_axis w terms.2.2.1)
  exact particle_coupling_read w kc ph.1 fit point
    ⟨_,j,_,o,q,j,aq_comm w ci ri,am_one_right w rj,aq_comm w ck rk,am_zero_left,
      ag_distrib w ik ci ck cp,(zero j).2,sum⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTripodPoint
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

/-- Pass from the two frame readings to the quadratic block. -/
theorem particle_tripod_block (w : rw_marked Q e o f M D₀ P)
    (xa : ap_value Q e o x e a) (xb : ap_value Q e o x f b)
    (aa : am_mul Q e o a a i) (ab : am_mul Q e o a b j) (bb : am_mul Q e o b b k) :
    BlockTwo Q e o f x i j k o := by
  obtain ⟨_,_,ru,_,_,vf,sum⟩ := particle_frame_at w x
  obtain ⟨xu,xv⟩ := ap_coordinates w sum vf ru
  have ua := ap_unique w xu xa
  have vb := ap_unique w xv xb
  obtain ⟨_,ai,_⟩ := am_total w xa.1 i
  obtain ⟨_,bi,_⟩ := am_total w xb.1 i
  obtain ⟨_,ak,_⟩ := am_total w xa.1 k
  obtain ⟨_,bk,_⟩ := am_total w xb.1 k
  exact ⟨a,b,_,_,_,_,⟨xa.1,xb.1,_,am_move w vf vb am_refl am_refl,
    (ag_rows w ua am_refl am_refl).mp sum⟩,⟨aa,ab,bb,ai,bi,ak,bk⟩,am_refl⟩


theorem particle_tripod_point (w : rw_marked Q e o f M D₀ P) (x : X) :
    ∃ a b i j k, ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      am_mul Q e o a a i ∧ am_mul Q e o a b j ∧ am_mul Q e o b b k ∧ BlockTwo Q e o f x i j k o := by
  obtain ⟨a,b,ra,rb,_,bf,sum⟩ := particle_frame_at w x
  obtain ⟨xe,xf⟩ := ap_coordinates w sum bf ra
  obtain ⟨_,aa,_⟩ := am_total w ra a
  obtain ⟨_,ab,_⟩ := am_total w ra b
  obtain ⟨_,bb,_⟩ := am_total w rb b
  exact ⟨a,b,_,_,_,xe,xf,aa,ab,bb,particle_tripod_block w xe xf aa ab bb⟩


theorem particle_tripod_equal (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (same : ∀ x, ∃ a, H' x a ∧ I' x a) : Equivalent H' I' := by
  intro x z
  obtain ⟨_,ha,ia⟩ := same x
  exact ⟨fun hz => particle_section_rows w kc pi.1 ia
      (particle_section_single w kc two three ph.1 ha hz),
    fun iz => particle_section_rows w kc ph.1 ha
      (particle_section_single w kc two three pi.1 ia iz)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTripodExchange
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

/-- Frame exchange forces equality of the endpoint coefficients.
    The cycle measurement fixes the mixed coefficient. -/
theorem particle_tripod_form (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ef : T' e f) (ph : PowerSpace Q e o K r H')
    (unit : CyclicMean Q e o t x y z H' e) (fixed : SectionMove T' H' H') :
    ∃ c, Aligned Q e c ∧ PlaneFit Q e o H' (BlockTwo Q e o f) c e c o := by
  obtain ⟨i,j,k,ri,rj,rk,fit⟩ := (particle_block_complete w kc two three ph.1).2.2.1 ph.2
  obtain ⟨he,hf⟩ := particle_tripod_ends w kc ph fit
  have ki := particle_section_single w kc two three ph.1 hf ((fixed ef i).mp he)
  have ej := (mixed H' i j k ph ri rj rk fit e).mp unit
  refine ⟨i,ri,?_⟩
  intro u a b c d block
  obtain ⟨_,hit,blend⟩ := fit u a b c d block
  exact ⟨_,hit,particle_blend_move w blend ⟨am_refl,am_rev ej,ki,am_refl⟩⟩


/-- Conversely the symmetric coefficients give equality at every
    exchanged point, including points with zero readings. -/
theorem particle_tripod_exchange (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (swap : ∀ x y, T' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b))
    (ph : PowerSpace Q e o K r H') (rc : Aligned Q e c)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) c e c o) :
    SectionMove T' H' H' := by
  intro u v uv z
  obtain ⟨a,b,i,j,k,ua,ub,aa,ab,bb,block⟩ := particle_tripod_point w u
  have vb := (first v b).mp ((swap u v uv b).2.mp ((second u b).mpr ub))
  have va := (second v a).mp ((swap u v uv a).1.mp ((first u a).mpr ua))
  have other := particle_tripod_block w vb va bb (aq_comm w ab ub.1) aa
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,ik⟩ := add i k
  obtain ⟨q,cp,_⟩ := am_total w rc p
  obtain ⟨_,sum⟩ := add q j
  have hu := particle_tripod_read w kc ph rc fit block ik cp sum
  have hv := particle_tripod_read w kc ph rc fit other (an_swap w ik) cp sum
  exact ⟨fun uz => particle_section_rows w kc ph.1 hv
      (particle_section_single w kc two three ph.1 hu uz),
    fun vz => particle_section_rows w kc ph.1 hu
      (particle_section_single w kc two three ph.1 hv vz)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTripodProbe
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

/-- At frame coordinates (1,i) the sum of squares vanishes.
    The pinned reversal has coordinates (i,1) there. Both values
    of the section are i independently of the endpoint readings. -/
theorem particle_tripod_probe (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (neg : IntrinsicSum Q e g o)
    (rev : ReverseReading K L Z') (cells : ∀ x y, Z' x y → K x y e ∧ L x y e) (pin : Z' e f)
    (ph : PowerSpace Q e o K r H') (rc : Aligned Q e c)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) c e c o) :
    H' o o ∧ ∃ u v i, Z' u v ∧ H' u i ∧ H' v i ∧ ¬ SameRow Q i o ∧
      ∀ j, am_star Q e o i j → am_mul Q e o g i j := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have block := particle_tripod_block w (ap_zero w e) (ap_zero w f) am_zero_left am_zero_left am_zero_left
  have ho := particle_tripod_read w kc ph rc fit block (zero o).1 (am_zero_right w rc) (zero o).1
  obtain ⟨i,j,_,_,ii,_,ij,_,_,star,sum,_⟩ := an_quarter w neg
  have ri := ad_axis w ii
  obtain ⟨u,_,_,_,bf,coord⟩ := particle_frame_make w am_unit ri
  obtain ⟨ue,uf⟩ := ap_coordinates w coord bf am_unit
  obtain ⟨v,uv⟩ := rev.1 u
  have fv := ((particle_reverse_pair w kc lp rev.1).mp rev uv pin e).mp ue
  have vf := ap_swap w fv am_star_one
  obtain ⟨d,ev,_⟩ := ap_total w e v
  have gap := particle_reverse_skew w kc lp rev cells u e v f i d uv pin uf ev
  have ve := ap_swap w ev (am_star_move w (am_star_rev w star) (an_unique w sum gap) am_refl)
  have left := particle_tripod_block w ue uf am_one_left am_one_left ii
  have right := particle_tripod_block w ve vf ii (am_one_right w ri) am_one_left
  have hu := particle_tripod_read w kc ph rc fit left neg (am_zero_right w rc) (zero i).1
  have hv := particle_tripod_read w kc ph rc fit right (an_swap w neg) (am_zero_right w rc) (zero i).1
  exact ⟨ho,u,v,i,uv,hu,hv,fun io => am_one_live w ((am_zero w ij).mpr (.inl io)),
    fun _ other => am_move w (sign_mul w neg sum) am_refl am_refl (am_star_congr w star other am_refl)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTripodPartner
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

/-- Read the reversed point in the frame pinned by Z e f.
    Its squares exchange after conjugation. Its mixed term
    acquires an additional minus sign. -/
theorem particle_tripod_reversal (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (neg : IntrinsicSum Q e g o)
    (rev : ReverseReading K L Z') (cells : ∀ x y, Z' x y → K x y e ∧ L x y e) (pin : Z' e f)
    (xy : Z' x y)
    (xa : ap_value Q e o x e a) (xb : ap_value Q e o x f b)
    (yu : ap_value Q e o y e u) (yv : ap_value Q e o y f v)
    (aa : am_mul Q e o a a i) (ab : am_mul Q e o a b j) (bb : am_mul Q e o b b k)
    (uu : am_mul Q e o u u I) (uv : am_mul Q e o u v J) (vv : am_mul Q e o v v N)
    (gj : am_mul Q e o g J l) :
    am_star Q e o i N ∧ am_star Q e o k I ∧ am_star Q e o j l := by
  have av := aq_star w (((particle_reverse_pair w kc lp rev.1).mp rev xy pin a).mp xa) yv
  obtain ⟨h,ey,_⟩ := ap_total w e y
  have bh := particle_reverse_skew w kc lp rev cells x e y f b h xy pin xb ey
  obtain ⟨z,gu,_⟩ := am_total w (an_axis w neg).1 u
  have bz := ac_star_product w (an_self w neg) (aq_star w ey yu)
    (sign_mul w neg (an_swap w bh)) gu
  exact ⟨ac_star_product w av av aa vv,
    ac_star_product w bz bz bb (aq_quad w (sign_unit w neg) uu gu gu am_one_left),
    ac_star_product w av bz ab (aq_comm w (am_compose w gu uv gj) yv.1)⟩


/-- The normalized section changes sign under the partner operation
    precisely when its common endpoint value is skew adjoint. -/
theorem particle_tripod_partner (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (rev : ReverseReading K L Z') (cells : ∀ x y, Z' x y → K x y e ∧ L x y e) (pin : Z' e f)
    (ph : PowerSpace Q e o K r H') (rc : Aligned Q e c)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) c e c o) :
    PartnerRead Q e o Z' H' (SectionScale Q e o g H') ↔
      ∃ C, am_star Q e o c C ∧ IntrinsicSum Q c C o := by
  have rg := (an_axis w neg).1
  constructor
  · intro partner
    obtain ⟨he,hf⟩ := particle_tripod_ends w kc ph fit
    obtain ⟨C,gc,_⟩ := am_total w rg c
    exact ⟨C,partner e f c C pin he ⟨c,hf,gc⟩,(an_left w neg).mp gc⟩
  rintro ⟨C,star,skew⟩ x y a b xy hx ⟨d,hy,gd⟩
  obtain ⟨_,_,i,j,k,xa,xb,aa,ab,bb,block⟩ := particle_tripod_point w x
  obtain ⟨_,_,I,J,N,yu,yv,uu,uv,vv,other⟩ := particle_tripod_point w y
  obtain ⟨_,gj,_⟩ := am_total w rg J
  obtain ⟨iN,kI,jJ⟩ := particle_tripod_reversal w kc lp neg rev cells pin xy xa xb yu yv
    aa ab bb uu uv vv gj
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,ik⟩ := add i k
  obtain ⟨P',ik'⟩ := add I N
  obtain ⟨q,cp,_⟩ := am_total w rc p
  obtain ⟨Q',cp',_⟩ := am_total w rc P'
  obtain ⟨h,sum⟩ := add q j
  obtain ⟨H,sum'⟩ := add Q' J
  obtain ⟨_,gq,_⟩ := am_total w rg Q'
  have first := particle_tripod_read w kc ph rc fit block ik cp sum
  have second := particle_tripod_read w kc ph rc fit other ik' cp' sum'
  have qstar := ac_star_product w star (ap_star_add w iN kI ik (an_swap w ik')) cp
    (am_compose w (sign_mul w neg skew) cp' gq)
  have gh := am_move w gd am_refl (particle_section_single w kc two three ph.1 hy second) am_refl
  exact am_star_move w (ap_star_add w qstar jJ sum (ag_distrib w sum' gq gj gh))
    (particle_section_single w kc two three ph.1 first hx) am_refl

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTripodSplit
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

/-- On the normalized exchange-symmetric family, existence of a
    complementary motion is exactly the negative partner test.
    The sign is detected at the quarter-turn probe. -/
theorem particle_tripod_split (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o)
    (rev : ReverseReading K L Z') (cells : ∀ x y, Z' x y → K x y e ∧ L x y e) (pin : Z' e f)
    (ph : PowerSpace Q e o K r H') (rc : Aligned Q e c)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) c e c o) :
    (∃ V', SplitMotion Q K H' V') ↔ PartnerRead Q e o Z' H' (SectionScale Q e o g H') := by
  obtain ⟨ho,u,v,i,uv,hu,hv,ni,forced⟩ := particle_tripod_probe w kc lp neg rev cells pin ph rc fit
  have live : ∃ x a, H' x a ∧ ¬ SameRow Q a o := ⟨u,i,hu,ni⟩
  have agree := (particle_factor_agreement w kc lp two three four ph.1 ho live).1
  have scaled := (particle_power_space w kc lp r).2.1.1 g H' (an_axis w neg).1 ph
  constructor
  · intro split
    obtain ⟨J',sj,partner⟩ := particle_partner_span w kc lp rev ph.1
    obtain ⟨a,ratio⟩ := (particle_pair_keep w kc lp two three ph live rev cells sj partner).mpr
      (agree.mp split)
    obtain ⟨j,jv⟩ := (particle_span w kc two three sj v).1
    have ai := ratio v i j hv jv
    have gi := forced j (partner u v i j uv hu jv)
    have ri := am_star_axis w (partner u v i j uv hu jv)
    have ag := (am_cancel w ni (aq_comm w ai ri) (aq_comm w gi ri)).mpr am_refl
    rintro x y b d xy hx ⟨z,hy,gz⟩
    obtain ⟨l,jy⟩ := (particle_span w kc two three sj y).1
    exact am_star_move w (partner x y b l xy hx jy) am_refl
      (am_congr w (ratio y z l hy jy) gz ag am_refl)
  intro partner
  apply agree.mpr
  apply (particle_pair_keep w kc lp two three ph live rev cells scaled.1 partner).mp
  refine ⟨g,?_⟩
  rintro x a b ha ⟨d,hd,gd⟩
  exact am_move w gd am_refl (particle_section_single w kc two three ph.1 hd ha) am_refl

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTripodExpand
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

/-- The endpoint columns read three times the pure squares. Derive
    the expansion of the measured section without dividing by three. -/
theorem particle_tripod_expand (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (ce : QuadraticColumn Q e o K r e A') (cf : QuadraticColumn Q e o K r f B')
    (pd : PowerSpace Q e o K r D') (fg : SectionProduct Q e o F' G' D')
    (ph : PowerSpace Q e o K r H') (rc : Aligned Q e c)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) c e c o) :
    Equivalent (SectionAdd Q (SectionScale Q e o c (SectionAdd Q A' B'))
      (SectionScale Q e o t D')) (SectionScale Q e o t H') := by
  have space := particle_power_space w kc lp r
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  have add := space.2.1.2
  have scale := space.2.1.1
  refine particle_tripod_equal w kc two three
    (add _ _ (scale c _ rc (add _ _ ce.1 cf.1)) (scale t _ rt pd)) (scale t _ rt ph) ?_
  intro x
  obtain ⟨a,b,i,j,k,xa,xb,aa,ab,bb,block⟩ := particle_tripod_point w x
  obtain ⟨_,dx⟩ := (particle_span w kc two three pd.1 x).1
  have dj := particle_section_rows w kc pd.1 dx (am_congr w
    (fg x a b _ ((first x a).mpr xa) ((second x b).mpr xb) dx) ab am_refl am_refl)
  have sum := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,ik⟩ := sum i k
  obtain ⟨q,cp,_⟩ := am_total w rc p
  obtain ⟨h,qj⟩ := sum q j
  obtain ⟨_,ti,_⟩ := am_total w rt i
  obtain ⟨_,tj,_⟩ := am_total w rt j
  obtain ⟨_,tk,_⟩ := am_total w rt k
  obtain ⟨_,tp,_⟩ := am_total w rt p
  obtain ⟨_,tq,_⟩ := am_total w rt q
  obtain ⟨_,th,_⟩ := am_total w rt h
  have ai := particle_metric_value w kc two three ce xa aa ti
  have bk := particle_metric_value w kc two three cf xb bb tk
  have hit := particle_tripod_read w kc ph rc fit block ik cp qj
  exact ⟨_,⟨_,_,⟨_,⟨_,_,ai,bk,ag_distrib w ik ti tk tp⟩,raq_cross w tp cp tq⟩,
    ⟨j,dj,tj⟩,ag_distrib w qj tq tj th⟩,⟨h,hit,th⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTripodMiddle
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

/-- Transfer the mixed reading along the same motion used for
    the orbit. Three times this reverse pairing is a half. -/
theorem particle_tripod_middle (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (six : IntrinsicSum Q t t s)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (read : ∀ H' a b, PowerSpace Q e o K r H' → ColumnPair Q e o K r H' D' a →
      CyclicMean Q e o t x y z H' b → am_mul Q e o s a b)
    (pd : PowerSpace Q e o K r D') (fix : SectionMove R' D' D')
    (ph : PowerSpace Q e o K r H') (unit : CyclicMean Q e o t x y z H' e)
    (pi : PowerSpace Q e o K r I') (ck : TableAction K R') (move : SectionMove R' I' H') :
    ∃ l, ColumnPair Q e o K r (SectionScale Q e o t D') I' l ∧ am_mul Q e o r l e := by
  obtain ⟨b,bd⟩ := all I' D' pi pd
  obtain ⟨B,db⟩ := all D' I' pd pi
  have star := particle_metric_hermitian w kc lp two three bd db
  have sb := read H' b e ph (particle_metric_motion w kc lp two three ck move fix bd) unit
  have tt := rc_self w (rc_succ (rc_succ (count_one w) two) three)
  have ss := ap_star_add w tt tt six six
  obtain ⟨_,sB,_⟩ := am_total w (am_star_axis w ss) B
  have eq := am_star_congr w (ac_star_product w ss star sb sB) am_star_one am_refl
  obtain ⟨l,tB,_⟩ := am_total w (am_star_axis w tt) B
  exact ⟨l,particle_metric_scale db tB,particle_reassociate w ((ri_double w two).mpr six) tB
    (am_move w sB am_refl am_refl eq)⟩


/-- Combine the measured endpoint columns before multiplying by c.
    Their contribution to the comparison with the neighbor is -cc*. -/
theorem particle_tripod_ends_pair (w : rw_marked Q e o f M D₀ P)
    (ce : QuadraticColumn Q e o K r e A') (cf : QuadraticColumn Q e o K r f B')
    (ru : Aligned Q e u) (eu : I' e u) (fv : I' f v) (uv : IntrinsicSum Q u v p) (cp : IntrinsicSum Q c p o)
    (star : am_star Q e o c C) (cc : am_mul Q e o c C h) :
    ∃ k, ColumnPair Q e o K r (SectionScale Q e o c (SectionAdd Q A' B')) I' k ∧
      IntrinsicSum Q h k o := by
  have rc := am_star_axis w star
  have rp := az_diff_axis w rc (am_null w) cp
  have add := (an_group w).reversible.toProbeSum.total
  have obtainStar : ∀ a, Aligned Q e a → ∃ b, am_star Q e o a b := by
    intro a ra
    obtain ⟨b,_,ab,_⟩ := am_star_total w ra
    exact ⟨b,ab⟩
  obtain ⟨U,us⟩ := obtainStar u ru
  obtain ⟨V,vs⟩ := obtainStar v (az_diff_axis w (am_star_axis w us) rp uv)
  obtain ⟨d,sum⟩ := add U V
  have ps := ap_star_add w us vs uv sum
  obtain ⟨b,cb⟩ := add C d
  have bo := am_star_congr w (ap_star_add w star ps cp cb) am_star_zero am_refl
  obtain ⟨k,cd,_⟩ := am_total w rc d
  exact ⟨k,particle_metric_scale (particle_metric_add (particle_metric_base ce eu us)
    (particle_metric_base cf fv vs) sum) cd,
    ag_distrib w ((ag_rows w am_refl am_refl bo).mp cb) cc cd (am_zero_right w rc)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTripodNeighbor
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

/-- The endpoint values on the preceding member are mc and nc.
    Their sum is the negative of c, with no restriction on c. -/
theorem particle_tripod_neighbor (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (ph : PowerSpace Q e o K r H') (rc : Aligned Q e c)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) c e c o)
    (ck : TableAction K R') (move : SectionMove R' I' H') :
    ∃ u v p, I' e u ∧ I' f v ∧ IntrinsicSum Q u v p ∧ IntrinsicSum Q c p o := by
  obtain ⟨_,ee,ff,ef⟩ := particle_primitive_basis w
  have fe := ap_swap w ef am_star_zero
  obtain ⟨x,ex⟩ := ck.total e
  obtain ⟨y,fy⟩ := ck.total f
  obtain ⟨_,xe,_⟩ := ap_total w x e
  obtain ⟨_,xf,_⟩ := ap_total w x f
  obtain ⟨_,ye,_⟩ := ap_total w y e
  obtain ⟨_,yf,_⟩ := ap_total w y f
  have xa := fr e x e _ ex ((first e e).mpr ee) ((first x _).mpr xe)
  have xb := gr e x o _ ex ((second e o).mpr ef) ((second x _).mpr xf)
  have ya := fr f y o _ fy ((first f o).mpr fe) ((first y _).mpr ye)
  have yb := gr f y e _ fy ((second f e).mpr ff) ((second y _).mpr yf)
  have ra := ad_axis w aa
  have rb := ad_axis w bb
  have xi := ap_compat w xe am_refl am_refl (am_congr w xa (am_one_right w ra) am_refl am_refl)
  have xj := ap_compat w xf am_refl am_refl (am_congr w xb (am_zero_right w rb) am_refl am_refl)
  have yi := ap_compat w ye am_refl am_refl (am_congr w ya (am_zero_right w ra) am_refl am_refl)
  have yj := ap_compat w yf am_refl am_refl (am_congr w yb (am_one_right w rb) am_refl am_refl)
  have left := particle_tripod_block w xi xj aa (am_zero_right w ra) am_zero_left
  have right := particle_tripod_block w yi yj am_zero_left am_zero_left bb
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨u,cm,_⟩ := am_total w rc m
  obtain ⟨v,cn,_⟩ := am_total w rc n
  obtain ⟨p,cg,_⟩ := am_total w rc g
  have hx := particle_tripod_read w kc ph rc fit left (zero m).2 cm (zero u).2
  have hy := particle_tripod_read w kc ph rc fit right (zero n).1 cn (zero v).2
  exact ⟨u,v,p,(move ex u).mpr hx,(move fy v).mpr hy,ag_distrib w mn cm cn cg,
    ag_distrib w neg (am_one_right w rc) cg (am_zero_right w rc)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTripodOrthogonal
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

/-- No perpendicular axes are prescribed in this comparison.
    The endpoint contribution cancels the mixed contribution
    exactly at twice the squared norm equal to one. -/
theorem particle_tripod_orthogonal (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (six : IntrinsicSum Q t t s)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (read : ∀ H' a b, PowerSpace Q e o K r H' → ColumnPair Q e o K r H' D' a →
      CyclicMean Q e o t x y z H' b → am_mul Q e o s a b)
    (pd : PowerSpace Q e o K r D') (fg : SectionProduct Q e o F' G' D')
    (fix : SectionMove R' D' D')
    (ph : PowerSpace Q e o K r H') (rc : Aligned Q e c)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) c e c o)
    (unit : CyclicMean Q e o t x y z H' e)
    (pi : PowerSpace Q e o K r I')
    (ck : TableAction K R') (move : SectionMove R' I' H')
    (star : am_star Q e o c C) :
    ColumnPair Q e o K r H' I' o ↔ ∃ h, am_mul Q e o c C h ∧ am_mul Q e o r h e := by
  obtain ⟨A',ce,_⟩ := particle_metric_column w kc two three e
  obtain ⟨B',cf,_⟩ := particle_metric_column w kc two three f
  have eq := particle_tripod_expand w kc lp two three first second ce cf pd fg ph rc fit
  obtain ⟨u,v,p,eu,fv,uv,cp⟩ := particle_tripod_neighbor w kc
    first second fr gr aa bb neg mn ph rc fit ck move
  obtain ⟨l,middle,rl⟩ := particle_tripod_middle w kc lp two three six all read pd fix ph unit pi ck move
  obtain ⟨h,cc,_⟩ := am_total w rc C
  obtain ⟨k,ends,hk⟩ := particle_tripod_ends_pair w ce cf
    (particle_section_aligned w kc pi.1 eu) eu fv uv cp star cc
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  have nt := roc_live w (rc_succ (count_one w) two) three
  constructor
  · intro empty
    obtain ⟨_,sum⟩ := (an_group w).reversible.toProbeSum.total k l
    have value := particle_metric_move (particle_metric_add ends middle sum) eq am_refl
    have blank := particle_metric_scale empty (am_zero_right w rt)
    have zo := particle_metric_single w kc lp two three all pi value blank
    have lh := an_unique w ((ag_rows w am_refl am_refl zo).mp sum) (an_swap w hk)
    exact ⟨h,cc,am_move w rl am_refl lh am_refl⟩
  rintro ⟨i,prod,ri⟩
  have lh := am_trans ((am_cancel w (ri_two_live w two) rl ri).mpr am_refl)
    (am_congr w prod cc am_refl am_refl)
  have cancel := (ag_rows w am_refl (am_rev lh) am_refl).mp (an_swap w hk)
  have val := particle_metric_move (particle_metric_add ends middle cancel) eq am_refl
  obtain ⟨_,hit,toZero⟩ := particle_metric_divide w kc ph rt nt val
  exact particle_metric_move hit (fun _ _ => Iff.rfl)
    ((am_cancel w nt toZero (am_zero_right w rt)).mpr am_refl)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTripodSelect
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

/-- Solve all the tests on a common section. Both directions are
    for the entire graph, with the same frame and motion. -/
theorem particle_tripod_select (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (six : IntrinsicSum Q t t s)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (read : ∀ H' a b, PowerSpace Q e o K r H' → ColumnPair Q e o K r H' D' a →
      CyclicMean Q e o t x y z H' b → am_mul Q e o s a b)
    (pd : PowerSpace Q e o K r D') (fg : SectionProduct Q e o F' G' D')
    (fix : SectionMove R' D' D')
    (ck : TableAction K R') (cl : TableAction L R')
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ef : T' e f) (swap : ∀ x y, T' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b))
    (rev : ReverseReading K L Z') (cells : ∀ x y, Z' x y → K x y e ∧ L x y e) (pin : Z' e f) :
    ∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔
      PowerSpace Q e o K r H' ∧ ∃ c, PlaneFit Q e o H' (BlockTwo Q e o f) c e c o ∧
        ∃ C, am_star Q e o c C ∧ IntrinsicSum Q c C o ∧
          ∃ h, am_mul Q e o c C h ∧ am_mul Q e o r h e := by
  intro H'
  constructor
  · rintro ⟨ph,unit,fixed,split,I',pi,move,zero⟩
    obtain ⟨c,rc,fit⟩ := particle_tripod_form w kc two three mixed ef ph unit fixed
    have partner := (particle_tripod_split w kc lp two three four neg rev cells pin ph rc fit).mp split
    obtain ⟨C,star,skew⟩ := (particle_tripod_partner w kc lp two three neg rev cells pin ph rc fit).mp partner
    exact ⟨ph,c,fit,C,star,skew,(particle_tripod_orthogonal w kc lp two three neg mn fr gr aa bb
      first second six all read pd fg fix ph rc fit unit pi ck move star).mp zero⟩
  rintro ⟨ph,c,fit,C,star,skew,norm⟩
  have rc := am_star_axis w star
  have unit := (mixed H' c e c ph rc am_unit rc fit e).mpr am_refl
  obtain ⟨I',pi,pull⟩ := particle_space_pull (particle_power_space w kc lp r) ck cl ph
  have move : SectionMove R' I' H' := fun {_ _} uv d => pull _ _ d uv
  exact ⟨ph,unit,particle_tripod_exchange w kc two three first second swap ph rc fit,
    (particle_tripod_split w kc lp two three four neg rev cells pin ph rc fit).mpr
      ((particle_tripod_partner w kc lp two three neg rev cells pin ph rc fit).mpr ⟨C,star,skew⟩),
    I',pi,move,(particle_tripod_orthogonal w kc lp two three neg mn fr gr aa bb
      first second six all read pd fg fix ph rc fit unit pi ck move star).mpr norm⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTripodPhase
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

/-- The two opposite quarter turns, scaled by the inverse of a real
    square root of two, realize both signs. Skew adjointness and the
    common norm then force every other candidate to have their square. -/
theorem particle_tripod_phase (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (neg : IntrinsicSum Q e g o) :
    ∃ a b, am_star Q e o a b ∧ IntrinsicSum Q a b o ∧
      ¬ SameRow Q a o ∧ ¬ SameRow Q b o ∧ ¬ SameRow Q a b ∧
      ∀ c, (∃ C, am_star Q e o c C ∧ IntrinsicSum Q c C o ∧
        ∃ v, am_mul Q e o c C v ∧ am_mul Q e o r v e) ↔
        SameRow Q c a ∨ SameRow Q c b := by
  obtain ⟨u,self,uu⟩ := ro_add w (ro_unit w).1 (ro_unit w).1 two
  have nr := ri_two_live w two
  have nu : ¬ SameRow Q u o := fun zero => nr ((am_zero w uu).mpr (.inl zero))
  obtain ⟨h,rh,_,_,uh,_⟩ := am_inverse w (am_star_axis w self) nu
  have fixed := ro_inv_fixed w self uh rh
  obtain ⟨v,hh,_⟩ := am_total w rh h
  have rv := aq_quad w uh uh uu hh am_one_left
  obtain ⟨i,j,_,_,ii,_,ij,_,_,star,sum,_⟩ := an_quarter w neg
  obtain ⟨a,ih,_⟩ := am_total w (ad_axis w ii) h
  obtain ⟨b,jh,_⟩ := am_total w (am_star_axis w (am_star_rev w star)) h
  have adj := ac_star_product w star fixed ih jh
  have opp := ad_right w (an_group w) sum ih jh am_zero_left
  have ab := aq_quad w ij hh ih jh am_one_left
  have nv : ¬ SameRow Q v o := fun zero => am_one_live w ((am_zero w rv).mpr (.inr zero))
  have na : ¬ SameRow Q a o := fun zero => nv ((am_zero w ab).mpr (.inl zero))
  have nb : ¬ SameRow Q b o := fun zero => nv ((am_zero w ab).mpr (.inr zero))
  refine ⟨a,b,adj,opp,na,nb,fun same => na ((an_fixed w opp).mp same),?_⟩
  intro c
  constructor
  · rintro ⟨C,_,skew,k,ck,rk⟩
    have kv := (am_cancel w nr rk rv).mpr am_refl
    obtain ⟨z,vz,_⟩ := (an_group w).inverse v
    have square : ∀ x y, IntrinsicSum Q x y o → am_mul Q e o x y v →
        am_mul Q e o x x z := by
      intro x y xy prod
      have rx := ad_axis w prod
      obtain ⟨_,xx,_⟩ := am_total w rx x
      have opposite := ag_distrib w xy xx prod (am_zero_right w rx)
      exact am_move w xx am_refl am_refl (an_unique w (an_swap w opposite) vz)
    have cc := square c C skew (am_move w ck am_refl am_refl kv)
    rcases rr_square_split w cc (square a b opp ab) with same|other
    · exact .inl same
    exact .inr (an_unique w (an_swap w other) opp)
  rintro (ca|cb)
  · exact ⟨b,am_star_move w adj (am_rev ca) am_refl,
      (ag_rows w (am_rev ca) am_refl am_refl).mp opp,
      v,am_move w ab (am_rev ca) am_refl am_refl,rv⟩
  exact ⟨a,am_star_move w (am_star_rev w adj) (am_rev cb) am_refl,
    (ag_rows w (am_rev cb) am_refl am_refl).mp (an_swap w opp),
    v,am_move w (aq_comm w ab (am_star_axis w (am_star_rev w adj))) (am_rev cb) am_refl am_refl,rv⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTripodClassify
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

/-- Both roots occur as endpoint measurements on actual sections.
    Every solution is equivalent to exactly one of the two. -/
theorem particle_tripod_classify (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (select : ∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔
      PowerSpace Q e o K r H' ∧ ∃ c, PlaneFit Q e o H' (BlockTwo Q e o f) c e c o ∧
        ∃ C, am_star Q e o c C ∧ IntrinsicSum Q c C o ∧
          ∃ h, am_mul Q e o c C h ∧ am_mul Q e o r h e) :
    ∃ a b U' V', am_star Q e o a b ∧ IntrinsicSum Q a b o ∧
      ¬ SameRow Q a o ∧ ¬ SameRow Q b o ∧ ¬ SameRow Q a b ∧
      CyclicAxis Q e o r t K x y z R' T' U' ∧ CyclicAxis Q e o r t K x y z R' T' V' ∧
      PlaneFit Q e o U' (BlockTwo Q e o f) a e a o ∧
      PlaneFit Q e o V' (BlockTwo Q e o f) b e b o ∧
      U' e a ∧ U' f a ∧ V' e b ∧ V' f b ∧ ¬ Equivalent U' V' ∧
      (∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔ Equivalent U' H' ∨ Equivalent V' H') := by
  obtain ⟨a,b,star,opp,na,nb,diff,roots⟩ := particle_tripod_phase w two neg
  have ra := am_star_axis w star
  have rb := am_star_axis w (am_star_rev w star)
  have make := (particle_block_realize w kc two three).2.1
  obtain ⟨U',su,pu,fu⟩ := make a e a ra am_unit ra
  obtain ⟨V',sv,pv,fv⟩ := make b e b rb am_unit rb
  have hu : PowerSpace Q e o K r U' := ⟨su,pu⟩
  have hv : PowerSpace Q e o K r V' := ⟨sv,pv⟩
  obtain ⟨ue,uf⟩ := particle_tripod_ends w kc hu fu
  obtain ⟨ve,vf⟩ := particle_tripod_ends w kc hv fv
  have first := (select U').mpr ⟨hu,a,fu,(roots a).mpr (.inl am_refl)⟩
  have second := (select V').mpr ⟨hv,b,fv,(roots b).mpr (.inr am_refl)⟩
  refine ⟨a,b,U',V',star,opp,na,nb,diff,first,second,fu,fv,ue,uf,ve,vf,
    fun eq => diff (particle_section_single w kc two three sv ((eq e a).mp ue) ve),?_⟩
  intro H'
  constructor
  · intro chosen
    obtain ⟨ph,c,fit,good⟩ := (select H').mp chosen
    rcases (roots c).mp good with ca|cb
    · exact .inl (particle_fit_same w kc two three _ (particle_block_two w two).1 su ph.1 fu fit
        ⟨am_rev ca,am_refl,am_rev ca,am_refl⟩)
    exact .inr (particle_fit_same w kc two three _ (particle_block_two w two).1 sv ph.1 fv fit
      ⟨am_rev cb,am_refl,am_rev cb,am_refl⟩)
  have lift : ∀ J', CyclicAxis Q e o r t K x y z R' T' J' → Equivalent J' H' → CyclicAxis Q e o r t K x y z R' T' H' := by
    intro J' chosen eq
    obtain ⟨pj,c,fit,good⟩ := (select J').mp chosen
    refine (select H').mpr ⟨(particle_power_space w kc lp r).2.2.1 _ _ pj eq,c,?_,good⟩
    intro u i j k l block
    obtain ⟨d,hit,read⟩ := fit u i j k l block
    exact ⟨d,(eq u d).mp hit,read⟩
  exact fun test => test.elim (lift U' first) (lift V' second)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTripodReflect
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

/-- The existing transverse half-turn exchanges the two normalized
    solutions up to a common sign. It fixes the marked unit. -/
theorem particle_tripod_reflect (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (pu : PowerSpace Q e o K r U') (pv : PowerSpace Q e o K r V')
    (ra : Aligned Q e a) (rb : Aligned Q e b) (opp : IntrinsicSum Q a b o)
    (fu : PlaneFit Q e o U' (BlockTwo Q e o f) a e a o)
    (fv : PlaneFit Q e o V' (BlockTwo Q e o f) b e b o) :
    ∃ Y', TableAction K Y' ∧ TableAction L Y' ∧ Y' e e ∧
        (∀ x z a b c, Y' x z → FramePoint Q e o f x a b → am_mul Q e o g b c →
          FramePoint Q e o f z a c) ∧ SectionMove Y' U' (SectionScale Q e o g V') := by
  have rg := (an_axis w neg).1
  have gg := sign_unit w neg
  obtain ⟨Y',ck,cl,ee,carry⟩ := particle_transverse w kc lp (i:=g) ⟨g,an_self w neg,gg⟩
  refine ⟨Y',ck,cl,ee,carry,?_⟩
  have scaled := (particle_power_space w kc lp r).2.1.1 g _ rg pv
  intro x y xy z
  obtain ⟨u,v,point⟩ := particle_frame_at w x
  obtain ⟨d,gv,_⟩ := am_total w rg v
  obtain ⟨_,_,_,df,sum⟩ := carry x y u v d xy point gv
  obtain ⟨yu,yd⟩ := ap_coordinates w sum df point.1
  obtain ⟨ru,_,_,vf,coord⟩ := point
  obtain ⟨xu,xv⟩ := ap_coordinates w coord vf ru
  obtain ⟨i,uu,_⟩ := am_total w xu.1 u
  obtain ⟨j,uv,_⟩ := am_total w xu.1 v
  obtain ⟨k,vv,_⟩ := am_total w xv.1 v
  obtain ⟨l,gj,_⟩ := am_total w rg j
  have ud := raq_cross w gv uv gj
  have dd := aq_quad w gg vv gv gv am_one_left
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,ik⟩ := add i k
  obtain ⟨q,ap,_⟩ := am_total w ra p
  obtain ⟨s,bp,_⟩ := am_total w rb p
  obtain ⟨m,qj⟩ := add q j
  obtain ⟨n,sl⟩ := add s l
  have hit := particle_tripod_read w kc pu ra fu (particle_tripod_block w xu xv uu uv vv) ik ap qj
  have other := particle_tripod_read w kc pv rb fv (particle_tripod_block w yu yd uu ud dd) ik bp sl
  have qs := ad_right w (an_group w) opp ap bp am_zero_left
  have mn := raq_neg_add w qs ((an_left w neg).mp gj) qj sl
  have back : SectionScale Q e o g V' y m := ⟨n,other,sign_mul w neg (an_swap w mn)⟩
  exact ⟨fun hz => particle_section_rows w kc scaled.1 back
      (particle_section_single w kc two three pu.1 hit hz),
    fun vz => particle_section_rows w kc pu.1 hit
      (particle_section_single w kc two three scaled.1 back vz)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTripodCarry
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

/-- Transport the two complementary actions together. The new
    action preserves the moved reading and still admits its
    displacement as a motion. -/
theorem particle_tripod_carry (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ck : TableAction K R') (move : SectionMove R' H' I')
    (split : ∃ V', SplitMotion Q K H' V') :
    ∃ W', SplitMotion Q K I' W' := by
  obtain ⟨V',vk,keep,W',wk,back⟩ := split
  have rev := hs_action_reverse ck
  refine ⟨_,action_chain (action_chain rev vk) ck,?_,_,action_chain (action_chain rev wk) ck,?_⟩
  · rintro x y ⟨p,⟨u,xu,up⟩,py⟩ z
    exact (move xu z).symm.trans ((keep up z).trans (move py z))
  rintro x y z ⟨p,⟨u,xu,up⟩,py⟩ ⟨q,⟨v,xv,vq⟩,qz⟩
  have vu := (hs_action_linear w kc lp rev).2.1 xv xu
  have pq := back u p q up (wk.respects ((hs_point_rows w kc lp v u).2.mp vu) am_refl vq)
  exact (hs_action_linear w kc lp ck).2.2.1 py qz xu pq

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTripodIndependent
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

/-- Pair an arbitrary vanishing combination with each member.
    This also excludes collapsed or proportional orbits. -/
theorem particle_tripod_independent (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J')
    (hi : ColumnPair Q e o K r H' I' o) (ij : ColumnPair Q e o K r I' J' o)
    (jh : ColumnPair Q e o K r J' H' o) (ih : ColumnPair Q e o K r I' H' o)
    (ji : ColumnPair Q e o K r J' I' o) (hj : ColumnPair Q e o K r H' J' o)
    (nl : ¬ SameRow Q l o)
    (hh : ColumnPair Q e o K r H' H' l) (ii : ColumnPair Q e o K r I' I' l)
    (jj : ColumnPair Q e o K r J' J' l) :
    ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        (∀ x, SectionAdd Q (SectionScale Q e o a H')
          (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J')) x o) →
        SameRow Q a o ∧ SameRow Q b o ∧ SameRow Q c o := by
  intro a b c ra rb rc blank
  let F' := SectionAdd Q (SectionScale Q e o a H')
    (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J'))
  have space := particle_power_space w kc lp r
  have mul := space.2.1.1
  have add := space.2.1.2
  have pf : PowerSpace Q e o K r F' :=
    add _ _ (mul a _ ra ph) (add _ _ (mul b _ rb pi) (mul c _ rc pj))
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have test : ∀ G' a b, PowerSpace Q e o K r G' → am_mul Q e o a l b →
      ColumnPair Q e o K r F' G' b → SameRow Q a o := by
    intro G' a b pg ab value
    have vanish := (particle_metric_separation w kc lp two three all pf).mpr blank G' pg
    exact ((am_zero w ab).mp (particle_metric_single w kc lp two three all pg value vanish)).elim
      (fun ao => ao) (fun lo => (nl lo).elim)
  obtain ⟨u,al,_⟩ := am_total w ra l
  obtain ⟨v,bl,_⟩ := am_total w rb l
  obtain ⟨p,cl,_⟩ := am_total w rc l
  have az := am_zero_right w ra
  have bz := am_zero_right w rb
  have cz := am_zero_right w rc
  exact ⟨test H' a u ph al (particle_metric_add (particle_metric_scale hh al)
      (particle_metric_add (particle_metric_scale ih bz) (particle_metric_scale jh cz) (zero o).1) (zero u).2),
    test I' b v pi bl (particle_metric_add (particle_metric_scale hi az)
      (particle_metric_add (particle_metric_scale ii bl) (particle_metric_scale ji cz) (zero v).2) (zero v).1),
    test J' c p pj cl (particle_metric_add (particle_metric_scale hj az)
      (particle_metric_add (particle_metric_scale ij bz) (particle_metric_scale jj cl) (zero p).1) (zero p).1)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTripodLength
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

/-- The one zero propagates to the other five pairings.
    The sum fixes each squared length in the recovered unit. -/
theorem particle_tripod_length (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (six : IntrinsicSum Q t t s)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (read : ∀ H' a b, PowerSpace Q e o K r H' → ColumnPair Q e o K r H' D' a →
      CyclicMean Q e o t x y z H' b → am_mul Q e o s a b)
    (pd : PowerSpace Q e o K r D') (fix : SectionMove R' D' D')
    (ph : PowerSpace Q e o K r H') (unit : CyclicMean Q e o t x y z H' e)
    (pi : PowerSpace Q e o K r I') (_pj : PowerSpace Q e o K r J')
    (ck : TableAction K R') (ih : SectionMove R' I' H')
    (ji : SectionMove R' J' I') (hj : SectionMove R' H' J')
    (sum : Equivalent (SectionAdd Q H' (SectionAdd Q I' J')) (SectionScale Q e o t D'))
    (hi : ColumnPair Q e o K r H' I' o) :
    ColumnPair Q e o K r H' I' o ∧ ColumnPair Q e o K r I' J' o ∧
      ColumnPair Q e o K r J' H' o ∧ ColumnPair Q e o K r I' H' o ∧
      ColumnPair Q e o K r J' I' o ∧ ColumnPair Q e o K r H' J' o ∧
      ∃ l, am_mul Q e o r l e ∧ ¬ SameRow Q l o ∧
        ColumnPair Q e o K r H' H' l ∧ ColumnPair Q e o K r I' I' l ∧
        ColumnPair Q e o K r J' J' l := by
  have jh := particle_metric_motion w kc lp two three ck hj ih hi
  have ij := particle_metric_motion w kc lp two three ck ji hj jh
  obtain ⟨_,pair⟩ := all I' H' pi ph
  have star := particle_metric_hermitian w kc lp two three hi pair
  have rev := particle_metric_move pair (fun _ _ => Iff.rfl) (am_star_congr w star am_star_zero am_refl)
  have other := particle_metric_motion w kc lp two three ck ih hj rev
  have last := particle_metric_motion w kc lp two three ck hj ji other
  obtain ⟨l,middle,rl⟩ := particle_tripod_middle w kc lp two three six all read pd fix ph unit pi ck ih
  have same : SectionMove R' (SectionScale Q e o t D') (SectionScale Q e o t D') :=
    section_scale (R:=R') (F:=D') (G:=D') fix
  have total := particle_metric_motion w kc lp two three ck same ih middle
  obtain ⟨a,ha⟩ := all H' H' ph ph
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have add := particle_metric_add ha (particle_metric_add rev jh (zero o).1) (zero a).2
  have al := particle_metric_single w kc lp two three all ph (particle_metric_move add sum am_refl) total
  have hh := particle_metric_move ha (fun _ _ => Iff.rfl) al
  have jj := particle_metric_motion w kc lp two three ck hj hj hh
  have ii := particle_metric_motion w kc lp two three ck ji ji jj
  exact ⟨hi,ij,jh,rev,last,other,l,rl,fun lo => am_one_live w ((am_zero w rl).mpr (.inr lo)),hh,ii,jj⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTripodSum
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

/-- A section and its two images add to three times its
    measured mean times the mixed product on the entire plane. -/
theorem particle_tripod_sum (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S') (cl : TableAction L R')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (pd : PowerSpace Q e o K r D') (dx : D' x e) (dy : D' y e) (dz : D' z e)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (mean : CyclicMean Q e o t x y z H' h) (scale : am_mul Q e o t h k) (rk : Aligned Q e k)
    (ih : SectionMove R' I' H') :
    ∃ J', PowerSpace Q e o K r J' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J' ∧
      Equivalent (SectionAdd Q H' (SectionAdd Q I' J')) (SectionScale Q e o k D') := by
  have space := particle_power_space w kc lp r
  obtain ⟨J',pj,pull⟩ := particle_space_pull space ck cl pi
  obtain ⟨lx,ly,lz⟩ := particle_cyclic_rotation w kc lp two three neg ck dk back xy xz ph
    (I':=I') (fun _ _ _ uv => ih uv _)
  obtain ⟨mx,my,mz⟩ := particle_cyclic_rotation w kc lp two three neg ck dk back xy xz pi pull
  obtain ⟨a,b,c,d,v,hx,hy,hz,bc,sum,th⟩ := mean
  have te := am_move w (am_one_right w rk) am_refl am_refl (am_congr w scale th am_refl am_refl)
  have ix := (lx b).mpr hy
  have iy := (ly c).mpr hz
  have iz := (lz a).mpr hx
  have jx := (mx c).mpr iy
  have jy := (my a).mpr iz
  have jz := (mz b).mpr ix
  refine ⟨J',pj,(fun {_ _} uv h => pull _ _ h uv),
    particle_cyclic_move w kc lp two three neg ck dk cl back xy xz unique ph pj hx hy hz jy jz jx,?_⟩
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,ca⟩ := add c a
  obtain ⟨l,ab⟩ := add a b
  have bca := az_rotate w bc ca (an_swap w sum)
  have cab := az_rotate w ca ab (an_swap w bca)
  exact unique _ _ v v v (space.2.1.2 _ _ ph (space.2.1.2 _ _ pi pj))
    (space.2.1.1 k _ rk pd)
    ⟨a,d,hx,⟨b,c,ix,jx,bc⟩,sum⟩ ⟨b,u,hy,⟨c,a,iy,jy,ca⟩,bca⟩
    ⟨c,l,hz,⟨a,b,iz,jz,ab⟩,cab⟩ ⟨e,dx,te⟩ ⟨e,dy,te⟩ ⟨e,dz,te⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTripodOrbit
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

/-- Every accepted starting section extends to a full orthogonal
    orbit. The two other sections also have their own displacement
    motions. The square lengths and sum use the same normalization. -/
theorem particle_tripod_orbit (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S') (cl : TableAction L R')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (pd : PowerSpace Q e o K r D') (dx : D' x e) (dy : D' y e) (dz : D' z e)
    (six : IntrinsicSum Q t t s)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (read : ∀ H' a b, PowerSpace Q e o K r H' → ColumnPair Q e o K r H' D' a →
      CyclicMean Q e o t x y z H' b → am_mul Q e o s a b)
    (fix : SectionMove R' D' D')
    (select : ∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔
      PowerSpace Q e o K r H' ∧ ∃ c, PlaneFit Q e o H' (BlockTwo Q e o f) c e c o ∧
        ∃ C, am_star Q e o c C ∧ IntrinsicSum Q c C o ∧
          ∃ h, am_mul Q e o c C h ∧ am_mul Q e o r h e) :
    ∀ H', CyclicAxis Q e o r t K x y z R' T' H' →
    (∀ Z', ReverseReading K L Z' → (∀ x y, Z' x y → K x y e ∧ L x y e) → Z' e f →
      PartnerRead Q e o Z' H' (SectionScale Q e o g H')) ∧
    ∃ I' J', PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J' ∧
      Equivalent (SectionAdd Q H' (SectionAdd Q I' J')) (SectionScale Q e o t D') ∧
      (∃ V', SplitMotion Q K I' V') ∧ (∃ W', SplitMotion Q K J' W') ∧
      (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        (∀ x, SectionAdd Q (SectionScale Q e o a H')
          (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J')) x o) →
        SameRow Q a o ∧ SameRow Q b o ∧ SameRow Q c o) ∧
      ColumnPair Q e o K r H' I' o ∧ ColumnPair Q e o K r I' J' o ∧
      ColumnPair Q e o K r J' H' o ∧ ColumnPair Q e o K r I' H' o ∧
      ColumnPair Q e o K r J' I' o ∧ ColumnPair Q e o K r H' J' o ∧
      ∃ l, am_mul Q e o r l e ∧ ¬ SameRow Q l o ∧
        ColumnPair Q e o K r H' H' l ∧ ColumnPair Q e o K r I' I' l ∧
        ColumnPair Q e o K r J' J' l := by
  intro H' axis
  obtain ⟨ph,c,fit,C,star,_⟩ := (select H').mp axis
  obtain ⟨_,unit,_,split,I',pi,ih,hi⟩ := axis
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  obtain ⟨J',pj,ji,hj,sum⟩ := particle_tripod_sum w kc lp two three neg ck dk cl back xy xz
    unique pd dx dy dz ph pi unit (am_one_right w rt) rt ih
  obtain ⟨_,ij,jh,ih',ji',hj',l,rl,nl,hh,ii,jj⟩ :=
    particle_tripod_length w kc lp two three six all read pd fix ph unit pi pj ck ih ji hj sum hi
  have next := particle_tripod_carry w kc lp ck hj split
  have last := particle_tripod_carry w kc lp ck ji next
  refine ⟨?_,I',J',pi,pj,ih,ji,hj,sum,last,next,
    particle_tripod_independent w kc lp two three all ph pi pj hi ij jh ih' ji' hj' nl hh ii jj,
    hi,ij,jh,ih',ji',hj',l,rl,nl,hh,ii,jj⟩
  intro Z' rev cells pin
  exact (particle_tripod_split w kc lp two three four neg rev cells pin ph
    (am_star_axis w star) fit).mp split

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTripodJoint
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

/-- The selected endpoint obeys twice its square equal to
    the negative unit. This uses both conjugacy and the norm. -/
theorem particle_tripod_equation (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (select : ∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔
      PowerSpace Q e o K r H' ∧ ∃ c, PlaneFit Q e o H' (BlockTwo Q e o f) c e c o ∧
        ∃ C, am_star Q e o c C ∧ IntrinsicSum Q c C o ∧
          ∃ h, am_mul Q e o c C h ∧ am_mul Q e o r h e) :
    ∀ H' c, CyclicAxis Q e o r t K x y z R' T' H' → H' e c →
      ∃ i, am_mul Q e o c c i ∧ am_mul Q e o r i g := by
  intro H' c axis hit
  obtain ⟨ph,a,fit,b,star,opp,h,ab,rh⟩ := (select H').mp axis
  have ac := particle_section_single w kc two three ph.1 (particle_tripod_ends w kc ph fit).1 hit
  have ra := am_star_axis w star
  obtain ⟨i,aa,_⟩ := am_total w ra a
  have ih := ag_distrib w opp aa ab (am_zero_right w ra)
  obtain ⟨_,ri,_⟩ := am_total w (ad_axis w rh) i
  have back := ag_distrib w (an_swap w ih) rh ri (am_zero_right w (ad_axis w rh))
  exact ⟨i,am_move w aa ac ac am_refl,am_move w ri am_refl am_refl (an_unique w back neg)⟩


/-- Establish the two solutions, their joint symmetry, and the
    complete orbit test in one and the same marked frame. -/
theorem particle_tripod_joint (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (six : IntrinsicSum Q t t s)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (read : ∀ H' a b, PowerSpace Q e o K r H' → ColumnPair Q e o K r H' D' a →
      CyclicMean Q e o t x y z H' b → am_mul Q e o s a b)
    (pd : PowerSpace Q e o K r D') (fg : SectionProduct Q e o F' G' D')
    (fix : SectionMove R' D' D')
    (ck : TableAction K R') (cl : TableAction L R')
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ef : T' e f) (swap : ∀ x y, T' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b))
    (rev : ReverseReading K L Z') (cells : ∀ x y, Z' x y → K x y e ∧ L x y e) (pin : Z' e f)
    (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (dx : D' x e) (dy : D' y e) (dz : D' z e) :
    (∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔
      PowerSpace Q e o K r H' ∧ ∃ c, PlaneFit Q e o H' (BlockTwo Q e o f) c e c o ∧
        ∃ C, am_star Q e o c C ∧ IntrinsicSum Q c C o ∧
          ∃ h, am_mul Q e o c C h ∧ am_mul Q e o r h e) ∧
    (∀ H' c, CyclicAxis Q e o r t K x y z R' T' H' → H' e c →
      ∃ i, am_mul Q e o c c i ∧ am_mul Q e o r i g) ∧
    (∃ a b U' V', am_star Q e o a b ∧ IntrinsicSum Q a b o ∧
      ¬ SameRow Q a o ∧ ¬ SameRow Q b o ∧ ¬ SameRow Q a b ∧
      CyclicAxis Q e o r t K x y z R' T' U' ∧ CyclicAxis Q e o r t K x y z R' T' V' ∧
      PlaneFit Q e o U' (BlockTwo Q e o f) a e a o ∧
      PlaneFit Q e o V' (BlockTwo Q e o f) b e b o ∧
      U' e a ∧ U' f a ∧ V' e b ∧ V' f b ∧ ¬ Equivalent U' V' ∧
      (∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔ Equivalent U' H' ∨ Equivalent V' H') ∧
      ∃ Y', TableAction K Y' ∧ TableAction L Y' ∧ Y' e e ∧
        (∀ x z a b c, Y' x z → FramePoint Q e o f x a b → am_mul Q e o g b c →
          FramePoint Q e o f z a c) ∧ SectionMove Y' U' (SectionScale Q e o g V')) ∧
    (∀ H', CyclicAxis Q e o r t K x y z R' T' H' →
    (∀ Z', ReverseReading K L Z' → (∀ x y, Z' x y → K x y e ∧ L x y e) → Z' e f →
      PartnerRead Q e o Z' H' (SectionScale Q e o g H')) ∧
    ∃ I' J', PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J' ∧
      Equivalent (SectionAdd Q H' (SectionAdd Q I' J')) (SectionScale Q e o t D') ∧
      (∃ V', SplitMotion Q K I' V') ∧ (∃ W', SplitMotion Q K J' W') ∧
      (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        (∀ x, SectionAdd Q (SectionScale Q e o a H')
          (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J')) x o) →
        SameRow Q a o ∧ SameRow Q b o ∧ SameRow Q c o) ∧
      ColumnPair Q e o K r H' I' o ∧ ColumnPair Q e o K r I' J' o ∧
      ColumnPair Q e o K r J' H' o ∧ ColumnPair Q e o K r I' H' o ∧
      ColumnPair Q e o K r J' I' o ∧ ColumnPair Q e o K r H' J' o ∧
      ∃ l, am_mul Q e o r l e ∧ ¬ SameRow Q l o ∧
        ColumnPair Q e o K r H' H' l ∧ ColumnPair Q e o K r I' I' l ∧
        ColumnPair Q e o K r J' J' l) := by
  have select := particle_tripod_select w kc lp two three four neg mn fr gr aa bb
    first second six all read pd fg fix ck cl mixed ef swap rev cells pin
  obtain ⟨u,v,U',V',star,opp,nu,nv,dist,hu,hv,fu,fv,ue,uf,ve,vf,apart,only⟩ :=
    particle_tripod_classify w kc lp two three neg select
  have mirror := particle_tripod_reflect w kc lp two three neg hu.1 hv.1
    (am_star_axis w star) (am_star_axis w (am_star_rev w star)) opp fu fv
  exact ⟨select,particle_tripod_equation w kc two three neg select,
    ⟨u,v,U',V',star,opp,nu,nv,dist,hu,hv,fu,fv,ue,uf,ve,vf,apart,only,mirror⟩,
    particle_tripod_orbit w kc lp two three four neg ck dk cl back xy xz unique
      pd dx dy dz six all read fix select⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTripodLive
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

/-- If a nonblank quadratic is perpendicular to its neighbor,
    its orbit mean cannot vanish, even before any exchange test. -/
theorem particle_tripod_nonzero (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S') (cl : TableAction L R')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (pd : PowerSpace Q e o K r D') (dx : D' x e) (dy : D' y e) (dz : D' z e)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (positive : ∀ H', PowerSpace Q e o K r H' →
      ∃ a, ColumnPair Q e o K r H' H' a ∧ ro_real_square Q e o a ∧
        (SameRow Q a o ↔ ∀ x, H' x o))
    (ph : PowerSpace Q e o K r H') (live : ∃ u v, H' u v ∧ ¬ SameRow Q v o)
    (pi : PowerSpace Q e o K r I') (ih : SectionMove R' I' H')
    (hi : ColumnPair Q e o K r H' I' o) :
    ¬ CyclicMean Q e o t x y z H' o := by
  intro mean
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  obtain ⟨_,_,_,hj,sum⟩ := particle_tripod_sum w kc lp two three neg ck dk cl back xy xz unique
    pd dx dy dz ph pi mean (am_zero_right w rt) (am_null w) ih
  have jh := particle_metric_motion w kc lp two three ck hj ih hi
  obtain ⟨_,val⟩ := all I' H' pi ph
  have star := particle_metric_hermitian w kc lp two three hi val
  have rev := particle_metric_move val (fun _ _ => Iff.rfl) (am_star_congr w star am_star_zero am_refl)
  obtain ⟨a,hh,_,zero⟩ := positive H' ph
  have oz := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have joined := particle_metric_add hh (particle_metric_add rev jh (oz o).1) (oz a).2
  obtain ⟨_,dh⟩ := all D' H' pd ph
  have ao := particle_metric_single w kc lp two three all ph (particle_metric_move joined sum am_refl)
    (particle_metric_scale dh am_zero_left)
  obtain ⟨u,v,hit,nv⟩ := live
  exact nv (particle_section_single w kc two three ph.1 hit (zero.mp ao u))


theorem particle_tripod_perpendicular (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (hi : ColumnPair Q e o K r H' I' o) (rc : Aligned Q e c) :
    ColumnPair Q e o K r (SectionScale Q e o c H') (SectionScale Q e o c I') o := by
  have pic := (particle_power_space w kc lp r).2.1.1 c _ rc pi
  obtain ⟨_,val⟩ := all H' _ ph pic
  obtain ⟨_,rs,star,_⟩ := am_star_total w rc
  obtain ⟨_,hit,mul⟩ := particle_metric_right_scale w kc pi.1 star val
  have zero := particle_metric_single w kc lp two three all pi hit hi
  have blank := particle_metric_move val (fun _ _ => Iff.rfl)
    (am_congr w mul (am_zero_right w rs) am_refl zero)
  exact particle_metric_scale blank (am_zero_right w rc)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTripodNormalize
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

/-- Every nonblank solution of the motion, exchange and perpendicularity
    comparisons has a unique multiplier giving unit mean. -/
theorem particle_tripod_normalize (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S') (cl : TableAction L R')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (pd : PowerSpace Q e o K r D') (dx : D' x e) (dy : D' y e) (dz : D' z e)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (positive : ∀ H', PowerSpace Q e o K r H' →
      ∃ a, ColumnPair Q e o K r H' H' a ∧ ro_real_square Q e o a ∧
        (SameRow Q a o ↔ ∀ x, H' x o))
    (cycle : CycleReading Q e o K r R' D' (CyclicMean Q e o t x y z)) (T' : X → X → Prop) :
    ∀ H', PowerSpace Q e o K r H' → (∃ u v, H' u v ∧ ¬ SameRow Q v o) →
      SectionMove T' H' H' → (∃ V', SplitMotion Q K H' V') →
      (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧ ColumnPair Q e o K r H' I' o) →
      ∃ c, Aligned Q e c ∧ ¬ SameRow Q c o ∧
        CyclicAxis Q e o r t K x y z R' T' (SectionScale Q e o c H') ∧
        ∀ b, Aligned Q e b → CyclicAxis Q e o r t K x y z R' T' (SectionScale Q e o b H') → SameRow Q b c := by
  rintro H' ph live fixed ⟨V',vk,held,comp⟩ ⟨I',pi,ih,hi⟩
  obtain ⟨a,ra,row⟩ := cycle.2.1 H' ph
  have na : ¬ SameRow Q a o := fun ao =>
    particle_tripod_nonzero w kc lp two three neg ck dk cl back xy xz unique pd dx dy dz
      all positive ph live pi ih hi ((row o).mpr (am_rev ao))
  obtain ⟨c,rc,nc,_,_,ca,_⟩ := am_inverse w ra na
  have scale := (particle_power_space w kc lp r).2.1.1
  have unit := cycle.2.2.1 H' c a e ph ca ((row a).mpr am_refl)
  refine ⟨c,rc,nc,⟨scale c _ rc ph,unit,
    section_scale (R:=T') (F:=H') (G:=H') fixed,
    ⟨V',vk,section_scale (R:=V') (F:=H') (G:=H') held,comp⟩,
    _,scale c _ rc pi,section_scale (R:=R') (F:=I') (G:=H') ih,
    particle_tripod_perpendicular w kc lp two three all ph pi hi rc⟩,?_⟩
  intro b rb other
  obtain ⟨d,ba,_⟩ := am_total w rb a
  have hit := cycle.2.2.1 H' b a d ph ba ((row a).mpr am_refl)
  obtain ⟨_,_,same⟩ := cycle.2.1 _ other.1
  have de := am_trans ((same d).mp hit) (am_rev ((same e).mp other.2.1))
  exact (am_cancel w na (aq_comm w ba ra) (aq_comm w ca ra)).mpr de

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTripodFrame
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

/-- Use a single frame for the two first weights and the quadratic
    orbit. The classification applies for every frame exchange. -/
theorem particle_tripod_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (tp : am_mul Q e o t p r) (tl : am_mul Q e o t l g)
    (rl : Aligned Q e l) (gap : IntrinsicSum Q e l p)
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n)
    (td : am_mul Q e o t d e) (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (mn : IntrinsicSum Q m n g) (mm : am_mul Q e o m m n) (nn : am_mul Q e o n n m)
    (prod : am_mul Q e o m n e) (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) (diff : ¬ SameRow Q m n) :
    ∃ x y z F' G' A' B' R' S',
      PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
      (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
      (PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e) ∧
      (PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e) ∧
      PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧
      SplitMotion Q K B' R' ∧ SplitMotion Q K B' S' ∧ TableAction L R' ∧ TableAction L S' ∧
      (∀ T', SplitMotion Q K B' T' → Equivalent T' R' ∨ Equivalent T' S') ∧
      R' x y ∧ S' x z ∧ (∀ u v, R' u v ↔ S' v u) ∧
      MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
      MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a ∧
      BlockTwo Q e o f x e e e o ∧ BlockTwo Q e o f y m e n o ∧ BlockTwo Q e o f z n e m o ∧
      (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
      (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l) ∧
      (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
      (∃ Φ, ProductReading Q e o K L Φ ∧
          (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
        (∀ Φ, ProductReading Q e o K L Φ →
          (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
          (∀ z, Φ e o z ↔ SameRow Q z l) ∧ (∀ z, Φ e e z ↔ SameRow Q z p) ∧
          (∀ z, Φ t e z ↔ SameRow Q z o) ∧ (∀ z, Φ t r z ↔ SameRow Q z e)) ∧
      (∀ Φ, Coupling Q e o t K Φ ↔
          (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
          (∀ x, PowerSpace Q e o K r (Φ x))) ∧
      let resolution := fun (i : X) (F' : X → X → Prop) =>
        let reads := fun Φ : X → X → X → Prop => Coupling Q e o t K Φ ∧
          ∀ y, AxisWeight Q e o K L i (fun v z => Φ v y z)
        (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
          ∃ Φ, reads Φ ∧ Φ x x a ∧ Φ x y b ∧ Φ x z c ∧
            ∀ Ψ, reads Ψ → Ψ x x a → Ψ x y b → Ψ x z c → ∀ u, Equivalent (Φ u) (Ψ u)) ∧
        (∀ H', PowerSpace Q e o K r H' → reads (OuterReading Q e o F' H') ∧
          Equivalent (OuterReading Q e o F' H' x) H') ∧
        (∀ Φ, reads Φ → ∀ u, Equivalent (Φ u) (OuterReading Q e o F' (Φ x) u))
      resolution o F' ∧ resolution e G' ∧
      CycleReading Q e o K r R' B' (CyclicMean Q e o t x y z) ∧
      (¬ PreservesDiagonal Q e o t K R' ∧ ¬ PreservesDiagonal Q e o t K S') ∧
      (∃ Z', ReverseReading K L Z' ∧ (∀ x y, Z' x y → K x y e ∧ L x y e) ∧ Z' e f) ∧
      let exchange := fun T' : X → X → Prop =>
        TableAction K T' ∧ TableAction L T' ∧ T' e f ∧ T' f e ∧
        ∀ x y, T' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b)
      (∃ T', exchange T') ∧ ∀ T', exchange T' →
        (∀ H', PowerSpace Q e o K r H' → (∃ u v, H' u v ∧ ¬ SameRow Q v o) →
          SectionMove T' H' H' → (∃ V', SplitMotion Q K H' V') →
          (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧ ColumnPair Q e o K r H' I' o) →
          ∃ c, Aligned Q e c ∧ ¬ SameRow Q c o ∧
            CyclicAxis Q e o r t K x y z R' T' (SectionScale Q e o c H') ∧
            ∀ b, Aligned Q e b → CyclicAxis Q e o r t K x y z R' T' (SectionScale Q e o b H') → SameRow Q b c) ∧
        (∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔
          PowerSpace Q e o K r H' ∧ ∃ c, PlaneFit Q e o H' (BlockTwo Q e o f) c e c o ∧
            ∃ C, am_star Q e o c C ∧ IntrinsicSum Q c C o ∧
              ∃ h, am_mul Q e o c C h ∧ am_mul Q e o r h e) ∧
        (∀ H' c, CyclicAxis Q e o r t K x y z R' T' H' → H' e c →
          ∃ i, am_mul Q e o c c i ∧ am_mul Q e o r i g) ∧
        (∃ a b U' V', am_star Q e o a b ∧ IntrinsicSum Q a b o ∧
          ¬ SameRow Q a o ∧ ¬ SameRow Q b o ∧ ¬ SameRow Q a b ∧
          CyclicAxis Q e o r t K x y z R' T' U' ∧ CyclicAxis Q e o r t K x y z R' T' V' ∧
          PlaneFit Q e o U' (BlockTwo Q e o f) a e a o ∧
          PlaneFit Q e o V' (BlockTwo Q e o f) b e b o ∧
          U' e a ∧ U' f a ∧ V' e b ∧ V' f b ∧ ¬ Equivalent U' V' ∧
          (∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔ Equivalent U' H' ∨ Equivalent V' H') ∧
          ∃ Y', TableAction K Y' ∧ TableAction L Y' ∧ Y' e e ∧
            (∀ x z a b c, Y' x z → FramePoint Q e o f x a b → am_mul Q e o g b c →
              FramePoint Q e o f z a c) ∧ SectionMove Y' U' (SectionScale Q e o g V')) ∧
        (∀ H', CyclicAxis Q e o r t K x y z R' T' H' →
        (∀ Z', ReverseReading K L Z' → (∀ x y, Z' x y → K x y e ∧ L x y e) → Z' e f →
          PartnerRead Q e o Z' H' (SectionScale Q e o g H')) ∧
        ∃ I' J', PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
          SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J' ∧
          Equivalent (SectionAdd Q H' (SectionAdd Q I' J')) (SectionScale Q e o t B') ∧
          (∃ V', SplitMotion Q K I' V') ∧ (∃ W', SplitMotion Q K J' W') ∧
          (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
            (∀ x, SectionAdd Q (SectionScale Q e o a H')
              (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J')) x o) →
            SameRow Q a o ∧ SameRow Q b o ∧ SameRow Q c o) ∧
          ColumnPair Q e o K r H' I' o ∧ ColumnPair Q e o K r I' J' o ∧
          ColumnPair Q e o K r J' H' o ∧ ColumnPair Q e o K r I' H' o ∧
          ColumnPair Q e o K r J' I' o ∧ ColumnPair Q e o K r H' J' o ∧
          ∃ l, am_mul Q e o r l e ∧ ¬ SameRow Q l o ∧
            ColumnPair Q e o K r H' H' l ∧ ColumnPair Q e o K r I' I' l ∧
            ColumnPair Q e o K r J' J' l) := by
  obtain ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,_,_,select,
    low,high,cycle,_,mixed,_,_,
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
      _,_,_,_,_,_,_,_,_,laws,pos,_,s,_,_,_,six,_,_,_,_,read,_⟩,fail⟩ :=
    particle_metric_frame w kc lp two three four neg opp ph tp tl rl gap roots td aa bb mn mm nn prod me ne diff
  have basis := particle_primitive_basis w
  obtain ⟨_,_,_,_,_,_,_,T',tk,tl',ef,fe,swap⟩ := particle_primitive_swap w kc lp basis first second
  obtain ⟨Z',rev,cells,pin⟩ := (particle_reverse_all w kc lp basis.2.1).mp basis
  have unique := particle_cyclic_unique w kc two three neg mn mm nn prod td row left right
  have bx := particle_line_unit_product w kc two three pb.1 fg hf.2.2 hg.2.2
  refine ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,select,
    low,high,cycle,fail,⟨Z',rev,cells,pin⟩,⟨T',tk,tl',ef,fe,swap⟩,?_⟩
  rintro V' ⟨_,_,hit,_,exchange⟩
  refine ⟨particle_tripod_normalize w kc lp two three neg test.1 dual.1 cl back xy xz unique
    pb bx ((test.2.1 xy e).mp bx) ((dual.2.1 xz e).mp bx) laws.1 pos cycle V',?_⟩
  exact particle_tripod_joint w kc lp two three four neg mn fr gr aa bb first second
    six laws.1 read pb fg test.2.1 test.1 cl mixed hit exchange rev cells pin dual.1
    back xy xz unique bx ((test.2.1 xy e).mp bx) ((dual.2.1 xz e).mp bx)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTripodReturn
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

/-- At every admitted unit, classify the cyclic axes and derive
    their complete orbits in the two recovered families. -/
theorem particle_tripod_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=

      ∃ f r t k g h l p d, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      IntrinsicSum Q e g o ∧ IntrinsicSum Q r h o ∧
      am_mul Q e o t l g ∧ am_mul Q e o t p r ∧ IntrinsicSum Q e l p ∧
      am_mul Q e o t d e ∧ IntrinsicSum Q d l o ∧ IntrinsicSum Q d p e ∧
      ¬ SameRow Q p l ∧ (∃ c, IntrinsicSum Q l l c ∧ IntrinsicSum Q p c o) ∧
      (¬ ∃ a b, IntrinsicSum Q a a l ∧ IntrinsicSum Q a b p ∧ IntrinsicSum Q b b l) ∧
      PlaneFrame Q e o e e f ∧
      SharedAtom Q e o K L (PowerSpace Q e o K e) ∧ SharedAtom Q e o K L (PowerSpace Q e o K r) ∧
      (∀ F : (X → X → Prop) → X → Prop,
      (∀ H' a b, PowerSpace Q e o K r H' → F H' a → F H' b → SameRow Q a b) →
      (∀ H' s a b, PowerSpace Q e o K r H' → am_mul Q e o s a b → F H' a →
        F (SectionScale Q e o s H') b) →
      (∀ T' H' J' a, TableAction K T' → TableAction L T' →
        PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
        SectionMove T' H' J' → F H' a → F J' a) →
      ∀ H' a, PowerSpace Q e o K r H' → F H' a → SameRow Q a o) ∧
      (∃ a b, SixthPair Q e o a b) ∧
      ∀ a b, SixthPair Q e o a b →
        Critical Q e o a ∧ Critical Q e o b ∧
        (∃ z, IntrinsicSum Q b z a ∧ NormAt Q e o z t ∧
          ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L z I F R) ∧
        ∃ m n, am_mul Q e o a a m ∧ am_mul Q e o b b n ∧
        ¬ SameRow Q m e ∧ ¬ SameRow Q n e ∧ ¬ SameRow Q m n ∧
        am_mul Q e o m m n ∧ am_mul Q e o n n m ∧ am_mul Q e o m n e ∧
        (∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n) ∧
        ∃ x y z F' G' A' B' R' S',
          PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
          (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
          (PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e) ∧
          (PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e) ∧
          PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧
          SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧
          SplitMotion Q K B' R' ∧ SplitMotion Q K B' S' ∧ TableAction L R' ∧ TableAction L S' ∧
          (∀ T', SplitMotion Q K B' T' → Equivalent T' R' ∨ Equivalent T' S') ∧
          R' x y ∧ S' x z ∧ (∀ u v, R' u v ↔ S' v u) ∧
          MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
          MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a ∧
          BlockTwo Q e o f x e e e o ∧ BlockTwo Q e o f y m e n o ∧ BlockTwo Q e o f z n e m o ∧
          (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
          (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l) ∧
          (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
          (∃ Φ, ProductReading Q e o K L Φ ∧
              (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
              (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
            (∀ Φ, ProductReading Q e o K L Φ →
              (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
              (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
              (∀ z, Φ e o z ↔ SameRow Q z l) ∧ (∀ z, Φ e e z ↔ SameRow Q z p) ∧
              (∀ z, Φ t e z ↔ SameRow Q z o) ∧ (∀ z, Φ t r z ↔ SameRow Q z e)) ∧
          (∀ Φ, Coupling Q e o t K Φ ↔
              (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
              (∀ x, PowerSpace Q e o K r (Φ x))) ∧
          let resolution := fun (i : X) (F' : X → X → Prop) =>
            let reads := fun Φ : X → X → X → Prop => Coupling Q e o t K Φ ∧
              ∀ y, AxisWeight Q e o K L i (fun v z => Φ v y z)
            (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
              ∃ Φ, reads Φ ∧ Φ x x a ∧ Φ x y b ∧ Φ x z c ∧
                ∀ Ψ, reads Ψ → Ψ x x a → Ψ x y b → Ψ x z c → ∀ u, Equivalent (Φ u) (Ψ u)) ∧
            (∀ H', PowerSpace Q e o K r H' → reads (OuterReading Q e o F' H') ∧
              Equivalent (OuterReading Q e o F' H' x) H') ∧
            (∀ Φ, reads Φ → ∀ u, Equivalent (Φ u) (OuterReading Q e o F' (Φ x) u))
          resolution o F' ∧ resolution e G' ∧
          CycleReading Q e o K r R' B' (CyclicMean Q e o t x y z) ∧
          (¬ PreservesDiagonal Q e o t K R' ∧ ¬ PreservesDiagonal Q e o t K S') ∧
          (∃ Z', ReverseReading K L Z' ∧ (∀ x y, Z' x y → K x y e ∧ L x y e) ∧ Z' e f) ∧
          let exchange := fun T' : X → X → Prop =>
            TableAction K T' ∧ TableAction L T' ∧ T' e f ∧ T' f e ∧
            ∀ x y, T' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b)
          (∃ T', exchange T') ∧ ∀ T', exchange T' →
            (∀ H', PowerSpace Q e o K r H' → (∃ u v, H' u v ∧ ¬ SameRow Q v o) →
              SectionMove T' H' H' → (∃ V', SplitMotion Q K H' V') →
              (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧ ColumnPair Q e o K r H' I' o) →
              ∃ c, Aligned Q e c ∧ ¬ SameRow Q c o ∧
                CyclicAxis Q e o r t K x y z R' T' (SectionScale Q e o c H') ∧
                ∀ b, Aligned Q e b → CyclicAxis Q e o r t K x y z R' T' (SectionScale Q e o b H') → SameRow Q b c) ∧
            (∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔
              PowerSpace Q e o K r H' ∧ ∃ c, PlaneFit Q e o H' (BlockTwo Q e o f) c e c o ∧
                ∃ C, am_star Q e o c C ∧ IntrinsicSum Q c C o ∧
                  ∃ h, am_mul Q e o c C h ∧ am_mul Q e o r h e) ∧
            (∀ H' c, CyclicAxis Q e o r t K x y z R' T' H' → H' e c →
              ∃ i, am_mul Q e o c c i ∧ am_mul Q e o r i g) ∧
            (∃ a b U' V', am_star Q e o a b ∧ IntrinsicSum Q a b o ∧
              ¬ SameRow Q a o ∧ ¬ SameRow Q b o ∧ ¬ SameRow Q a b ∧
              CyclicAxis Q e o r t K x y z R' T' U' ∧ CyclicAxis Q e o r t K x y z R' T' V' ∧
              PlaneFit Q e o U' (BlockTwo Q e o f) a e a o ∧
              PlaneFit Q e o V' (BlockTwo Q e o f) b e b o ∧
              U' e a ∧ U' f a ∧ V' e b ∧ V' f b ∧ ¬ Equivalent U' V' ∧
              (∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔ Equivalent U' H' ∨ Equivalent V' H') ∧
              ∃ Y', TableAction K Y' ∧ TableAction L Y' ∧ Y' e e ∧
                (∀ x z a b c, Y' x z → FramePoint Q e o f x a b → am_mul Q e o g b c →
                  FramePoint Q e o f z a c) ∧ SectionMove Y' U' (SectionScale Q e o g V')) ∧
            (∀ H', CyclicAxis Q e o r t K x y z R' T' H' →
            (∀ Z', ReverseReading K L Z' → (∀ x y, Z' x y → K x y e ∧ L x y e) → Z' e f →
              PartnerRead Q e o Z' H' (SectionScale Q e o g H')) ∧
            ∃ I' J', PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
              SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J' ∧
              Equivalent (SectionAdd Q H' (SectionAdd Q I' J')) (SectionScale Q e o t B') ∧
              (∃ V', SplitMotion Q K I' V') ∧ (∃ W', SplitMotion Q K J' W') ∧
              (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
                (∀ x, SectionAdd Q (SectionScale Q e o a H')
                  (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J')) x o) →
                SameRow Q a o ∧ SameRow Q b o ∧ SameRow Q c o) ∧
              ColumnPair Q e o K r H' I' o ∧ ColumnPair Q e o K r I' J' o ∧
              ColumnPair Q e o K r J' H' o ∧ ColumnPair Q e o K r I' H' o ∧
              ColumnPair Q e o K r J' I' o ∧ ColumnPair Q e o K r H' J' o ∧
              ∃ l, am_mul Q e o r l e ∧ ¬ SameRow Q l o ∧
                ColumnPair Q e o K r H' H' l ∧ ColumnPair Q e o K r I' I' l ∧
                ColumnPair Q e o K r J' J' l)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨t,three⟩ := add r e
  obtain ⟨k,four⟩ := add t e
  obtain ⟨g,neg⟩ := (an_group w).reversible.onto e o
  obtain ⟨h,opp⟩ := (an_group w).reversible.onto r o
  obtain ⟨d,p,l,td,tp,tl,dp,dl,diff,gap,sum,_⟩ := particle_third_balance w two three neg
  have rl := az_diff_axis w (ad_axis w (am_reverse w td)) (ad_axis w (am_zero_left (x:=e))) dl
  obtain ⟨_,lin,quad,_⟩ := particle_four_atoms w kc lp two three four
  refine ⟨f,r,t,k,g,h,l,p,d,two,three,four,neg,opp,tl,tp,gap,td,dl,dp,diff,sum,
    particle_composition_obstruction w two diff,particle_primitive_basis w,lin,quad,
    particle_cyclic_scalar w kc lp two,sixth_pair w,?_⟩
  intro a b ph
  obtain ⟨_,ca,cb,_⟩ := particle_factor_six w ph
  obtain ⟨z,bz,norm,_,graph⟩ := particle_factor_gap w kc lp two three ph
  obtain ⟨m,bm,aa,_⟩ := particle_trace_phase w ph neg
  obtain ⟨n,an,bb,_⟩ := particle_trace_phase w (sixth_reverse w ph) neg
  obtain ⟨me,ne,dist,mm,nn,mn,roots⟩ := particle_center_roots w ph aa bb
  obtain ⟨s,ms⟩ := add m n
  have mg := (ag_rows w am_refl am_refl
    (an_unique w (raq_neg_add w bm an (sixth_reverse w ph).2.1 ms) neg)).mp ms
  exact ⟨ca,cb,⟨z,bz,norm,graph⟩,m,n,aa,bb,me,ne,dist,mm,nn,mn,roots,
    particle_tripod_frame w kc lp two three four neg opp ph tp tl rl gap roots td aa bb mg mm nn mn me ne dist⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.particle_cyclic_return
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.particle_metric_return
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.particle_tripod_return

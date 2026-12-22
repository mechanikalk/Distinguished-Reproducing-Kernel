import ParticleTurnsClassify
import ParticleTurnsCycle
import ParticleTurnsMix
import ParticleTurnsPartner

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

/-- Work on the very same cycle and at the unique scale fixed by
    composition. All signs and coordinate measurements below are
    consequences. The gain classification runs in both directions. -/
theorem particle_turns_joint (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ck : TableAction K R') (dk : TableAction K S') (inv : ∀ u v, R' u v ↔ S' v u)
    (area : ∀ x y u v a, R' x u → R' y v → wa Q e f o x y a → wa Q e f o u v a)
    (phases : SixthPair Q e o a b) (gap : IntrinsicSum Q b h a)
    (norm : NormAt Q e o h t)
    (td : am_mul Q e o t d e) (dp : IntrinsicSum Q d p e) (dl : IntrinsicSum Q d l o)
    (np : ¬ SameRow Q p o)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J')
    (ih : SectionMove R' I' H') (ji : SectionMove R' J' I')
    (mh : CyclicMean Q e o t x y z H' e)
    (mi : CyclicMean Q e o t x y z I' e)
    (mj : CyclicMean Q e o t x y z J' e)
    (partner : ∀ Z', ReverseReading K L Z' → (∀ x y, Z' x y → K x y e ∧ L x y e) → Z' e f →
      PartnerRead Q e o Z' H' (SectionScale Q e o g H'))
    (rs : Aligned Q e s) (ns : ¬ SameRow Q s o) (sh : am_mul Q e o s h e) :
    let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
      ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
        AreaOutput Q e o f (SectionScale Q e o d J') x p
    let turn := fun (d : X) (H' : X → X → Prop) =>
      PowerSpace Q e o K r (SectionScale Q e o d H') ∧
        (∀ a u s, AreaOutput Q e o f (SectionScale Q e o d H') a u → AreaOutput Q e o f (SectionScale Q e o d H') u s → IntrinsicSum Q a s o) ∧
        ∀ x y z u v, AreaOutput Q e o f (SectionScale Q e o d H') x y →
          AreaOutput Q e o f (SectionScale Q e o d H') y z →
          AreaOutput Q e o f (SectionScale Q e o d H') z u →
          AreaOutput Q e o f (SectionScale Q e o d H') u v →
          SameRow Q v x ∧ (SameRow Q z x ↔ SameRow Q x o)
    let maps := fun (d : X) (H' : X → X → Prop) => AreaOutput Q e o f (SectionScale Q e o d H')
    let axis := fun (d : X) (H' I' J' : X → X → Prop) =>
      TableAction K (maps d H') ∧ TableAction L (maps d H') ∧
      PlaneDet Q e o f (maps d H') e ∧
      (∀ x y u v a, maps d H' x u → maps d H' y v → wa Q e f o x y a → wa Q e f o u v a) ∧
      MotionGain Q e o (maps d H') H' e ∧ MotionGain Q e o (maps d H') I' g ∧
      MotionGain Q e o (maps d H') J' g
    let mix := fun (s : X) (H' : X → X → Prop) =>
      (∀ u v, maps s H' e u → maps s H' f v →
        F' u s ∧ ∃ i j k, G' u i ∧ F' v j ∧ G' v k ∧ IntrinsicSum Q s k o ∧
          am_star Q e o s k ∧ am_mul Q e o k k l ∧
          NormAt Q e o k d ∧ NormAt Q e o i p ∧ NormAt Q e o j p) ∧
      (¬ ∃ a, MotionGain Q e o (maps s H') F' a) ∧
      (¬ ∃ b, MotionGain Q e o (maps s H') G' b)
    turn s H' → turn s I' → turn s J' →
    returns s H' I' J' → returns s I' J' H' → returns s J' H' I' →
    am_mul Q e o s s l ∧ NormAt Q e o s d ∧
    mix s H' ∧ mix s I' ∧ mix s J' ∧
    axis s H' I' J' ∧ axis s I' J' H' ∧ axis s J' H' I' ∧
    (∀ D A B C, (∃ U', TableAction K U' ∧ TableAction L U' ∧ PlaneDet Q e o f U' D ∧
      MotionGain Q e o U' H' A ∧ MotionGain Q e o U' I' B ∧ MotionGain Q e o U' J' C) ↔
      NormAt Q e o D e ∧ ∃ a b c, am_mul Q e o D a A ∧ am_mul Q e o D b B ∧
      am_mul Q e o D c C ∧ am_mul Q e o a a e ∧ am_mul Q e o b b e ∧ am_mul Q e o a b c) := by
  intro returns turn maps axis mix th ti tj hi ij jh
  have basis := particle_primitive_basis w
  obtain ⟨Z',rev,cells,pin⟩ := (particle_reverse_all w kc lp basis.2.1).mp basis
  have read := particle_turns_partner w neg phases gap norm sh (partner Z' rev cells pin)
  have ah := particle_turns_seed w kc lp two three neg rev cells pin th.1 read th.2.1
  have ai := particle_turns_cycle w kc lp two three ck dk inv area ti.1
    (section_scale (F:=I') (G:=H') (R:=R') (a:=s) ih) ah.1
  have aj := particle_turns_cycle w kc lp two three ck dk inv area tj.1
    (section_scale (F:=J') (G:=I') (R:=R') (a:=s) ji) ai.1
  have one := particle_closure_symmetry w kc two three th.1 ti.1 tj.1 hi
  have two' := particle_closure_symmetry w kc two three ti.1 tj.1 th.1 ij
  have last := particle_closure_symmetry w kc two three tj.1 th.1 ti.1 jh
  have h1 := particle_turns_signs w kc two three neg rs ns th.1 ti.1 tj.1 th.2.1 one last ah
  have i1 := particle_turns_signs w kc two three neg rs ns ti.1 tj.1 th.1 ti.2.1 two' one ai
  have j1 := particle_turns_signs w kc two three neg rs ns tj.1 th.1 ti.1 tj.2.1 last two' aj
  have sd := particle_turns_norm w norm sh td
  have ss := particle_turns_signed w phases gap norm sh td dl
  exact ⟨ss,sd,
    particle_turns_mix w kc lp two three neg first second mixed ph mh rs th.1 sd dp ns dl ss np ah.1,
    particle_turns_mix w kc lp two three neg first second mixed pi mi rs ti.1 sd dp ns dl ss np ai.1,
    particle_turns_mix w kc lp two three neg first second mixed pj mj rs tj.1 sd dp ns dl ss np aj.1,
    h1,i1,j1,particle_turns_classify w kc lp two three ph pi pj neg th.1 ti.1 tj.1
      th.2.1 ti.2.1 hi h1 i1 j1⟩

#print axioms particle_turns_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

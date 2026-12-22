import ParticleSharedGain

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

variable {A' B' C' D' E' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Equal gains on the two recovered coordinates determine the action
    on every point, with no assumed value for its norm. -/
theorem particle_shared_scalar (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kt : TableAction K T') (rs : Aligned Q e s)
    (ft : MotionGain Q e o T' F' s) (gt : MotionGain Q e o T' G' s) :
    Equivalent T' (am_mul Q e o s) := by
  have forward : ∀ x y, T' x y → am_mul Q e o s x y := by
    intro x y xy
    obtain ⟨u,sx,_⟩ := am_total w rs x
    obtain ⟨a,xa,_⟩ := ap_total w x e
    obtain ⟨b,xb,_⟩ := ap_total w x f
    obtain ⟨c,yc,_⟩ := ap_total w y e
    obtain ⟨d,yd,_⟩ := ap_total w y f
    have sa := ft x y a c xy ((first x a).mpr xa) ((first y c).mpr yc)
    have sb := gt x y b d xy ((second x b).mpr xb) ((second y d).mpr yd)
    have uy := frame_separates w (particle_primitive_basis w)
      (ap_linear w xa sx sa) yc (ap_linear w xb sx sb) yd
    exact am_move w sx am_refl am_refl uy
  intro x y
  refine ⟨forward x y,?_⟩
  intro sy
  obtain ⟨u,xu⟩ := kt.total x
  have uy := am_congr w (forward x u xu) sy am_refl am_refl
  exact kt.respects am_refl ((hs_point_rows w kc lp u y).2.mp uy) xu

/-- A common gain enters once on the first input and twice on the
    second. The common nonzero mean measures their product exactly. -/
theorem particle_shared_cube (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (means : ∀ H', PowerSpace Q e o K r H' → ∃ j, Aligned Q e j ∧
      ∀ c, CyclicMean Q e o t x y z H' c ↔ SameRow Q c j)
    (times : ∀ H' j a b, CyclicMean Q e o t x y z H' j →
      am_mul Q e o a j b → CyclicMean Q e o t x y z (SectionScale Q e o a H') b)
    (kt : TableAction K T') (rs : Aligned Q e s)
    (eq : Equivalent T' (am_mul Q e o s))
    (ph : PowerSpace Q e o K r H') (pc : PowerSpace Q e o K r C')
    (hj : CyclicMean Q e o t x y z H' j) (ck : CyclicMean Q e o t x y z C' k)
    (jz : am_mul Q e o j Z e) (kz : am_mul Q e o k Z e)
    (mv : SectionMove T' H' (SectionScale Q e o s C')) :
    hs_cube Q e o s e ∧ Equivalent H' C' := by
  obtain ⟨l,ss,_⟩ := am_total w rs s
  obtain ⟨d,sl,_⟩ := am_total w rs l
  have rd := am_closed w sl (am_closed w ss rs)
  have pow := (rpow_step w (rpow_one w rs) two).mpr ss
  have sub : ∀ p q, SectionScale Q e o d C' p q → SectionScale Q e o e H' p q := by
    rintro p q ⟨u,cu,du⟩
    obtain ⟨v,pv⟩ := kt.total p
    obtain ⟨c,lu,vc⟩ := particle_power_gain w pc.2 pow _ _ _ ((eq p v).mp pv) cu
    obtain ⟨_,sc,_⟩ := am_total w rs c
    have sq := am_move w sc am_refl am_refl (am_congr w (am_compose w sl lu sc) du am_refl am_refl)
    exact ⟨q,(mv pv q).mpr ⟨c,vc,sq⟩,am_one_left⟩
  have ed := particle_shared_balance w kc lp means times ph am_unit rd hj ck jz kz sub
  have same : ∀ p q, C' p q → H' p q := fun p q cq =>
    (particle_mean_identity w kc ph p q).mp (sub p q ⟨q,cq,am_move w am_one_left ed am_refl am_refl⟩)
  refine ⟨⟨l,ss,am_move w sl am_refl am_refl (am_rev ed)⟩,?_⟩
  intro p q
  refine ⟨?_,same p q⟩
  intro hq
  obtain ⟨u,cu⟩ := (particle_span w kc two three pc.1 p).1
  exact particle_section_rows w kc pc.1 cu
    (particle_section_single w kc two three ph.1 (same p u cu) hq)

#print axioms particle_shared_scalar
#print axioms particle_shared_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import ParticleSharedReturn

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

/-- A surviving exact pair measures the product of the gain of its
    first reading and the transverse gain. The mean is already fixed. -/
theorem particle_mixing_capture (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j) (Z : X) (R' : X → X → Prop) :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let exactGraph := fun (H' : X → X → Prop) => ∃ I' J', cycle H' I' J' ∧ read H' I' J'
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    let retains := fun (T' U' : X → X → Prop) =>
      ∃ H' C', exactGraph H' ∧ exactGraph C' ∧ carries T' U' H' U' C'
    (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
      ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
      am_mul Q e o j Z e ∧ am_star Q e o i k ∧
      (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) →
    (∀ V' U' s a, TableAction K V' →
      (∀ x z a b c, V' x z → FramePoint Q e o f x a b → am_mul Q e o s b c →
        FramePoint Q e o f z a c) → Aligned Q e s → PowerSpace Q e o K e U' → U' x e →
      MotionGain Q e o V' U' a → retains V' U' → am_mul Q e o s a e) := by
  intro cycle read exactGraph carries retains equation V' U' s a kv carry rs pu ux gain
  rintro ⟨H',C',⟨I',J',orbit,hit⟩,⟨A',B',other,good⟩,move⟩
  obtain ⟨i,j,k,ei,fk,hj,jz,_,n,h,norm,tn,rh⟩ := (equation _ _ _ orbit).mp hit
  obtain ⟨p,q,l,ep,fl,cq,qz,_,_⟩ := (equation _ _ _ other).mp good
  have ni : ¬ SameRow Q i o := fun io => am_one_live w
    ((am_zero w rh).mpr (.inr ((am_zero w tn).mpr (.inr ((norm_zero w norm).mpr io)))))
  have nz : ¬ SameRow Q Z o := fun zo => am_one_live w ((am_zero w jz).mpr (.inr zo))
  have nq : ¬ SameRow Q q o := fun qo => am_one_live w ((am_zero w qz).mpr (.inl qo))
  obtain ⟨u,xu⟩ := kv.total x
  obtain ⟨v,ev⟩ := kv.total e
  obtain ⟨b,ub⟩ := (particle_span w kc two three pu.1 u).1
  have ae := gain _ _ _ _ xu ux ub
  have ra := ad_axis w ae
  have ua := particle_section_rows w kc pu.1 ub (am_congr w ae (am_one_right w ra) am_refl am_refl)
  obtain ⟨mv,_⟩ := particle_shared_gain w kc two three pu pu orbit.1 other.1 xu ev ux ua ei ni move
  have fh := particle_shared_fit w kc two three mixed orbit.1 ei fk hj
  have fc := particle_shared_fit w kc two three mixed other.1 ep fl cq
  obtain ⟨P₁,ap,_⟩ := am_total w ra p
  obtain ⟨Q₁,aq,_⟩ := am_total w ra q
  obtain ⟨L₁,al,_⟩ := am_total w ra l
  have chart := particle_chart_scale w ((particle_block_chart w (d:=o)).2.1 fc)
    ap aq al (am_zero_right w ra)
  obtain ⟨m,ss,_⟩ := am_total w rs s
  obtain ⟨d,sm,_⟩ := am_total w rs m
  obtain ⟨Y,sq,_⟩ := am_total w rs Q₁
  obtain ⟨W,ml,_⟩ := am_total w (am_closed w ss rs) L₁
  have pulled : SectionChart Q e o f H' P₁ Y W o := by
    intro a x point
    obtain ⟨y,xy⟩ := kv.total x
    obtain ⟨c,sa,_⟩ := am_total w rs a
    obtain ⟨z,hz,ray⟩ := chart c y (carry x y e a c xy point sa)
    exact ⟨z,(mv xy z).mpr hz,particle_dilate w ss sm sq ml
      (am_zero_right w (am_closed w sm (am_closed w ss rs)))
      point.2.1 (aq_comm w sa point.2.1) ray⟩
  have yj := (particle_chart_unique w kc two three orbit.1.1 pulled
    ((particle_block_chart w (d:=o)).2.1 fh)).2.1
  have yq := am_trans yj (particle_action_cancel w nz jz qz)
  obtain ⟨_,sa,_⟩ := am_total w rs a
  have ge := particle_action_cancel w nq
    (am_move w (am_compose w sa aq sq) am_refl am_refl yq) am_one_left
  exact am_move w sa am_refl am_refl ge

#print axioms particle_mixing_capture
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

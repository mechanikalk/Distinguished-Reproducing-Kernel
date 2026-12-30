import ParticleTraceRead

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

/-- An involutive multiplier undoes its own action. -/
theorem particle_trace_undo (w : rw_marked Q e o f M D₀ P)
    (sq : am_mul Q e o d d e) (ax : am_mul Q e o d a x) : am_mul Q e o d x a := by
  obtain ⟨b,xb,_⟩ := am_total w (ad_axis w sq) x
  exact am_move w xb am_refl am_refl
    (am_congr w (am_compose w sq ax xb) am_one_left am_refl am_refl)

/-- The three readings are taken at x and both its neighbors.
    Divide their signed sum by the same three recovered from the unit. -/
theorem particle_trace_average (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K R') (dk : TableAction K S')
    (sq : am_mul Q e o d d e) (sf : SectionSpan Q e o (fun _ => True) K F') :
    ∃ A', SectionSpan Q e o (fun _ => True) K A' ∧
      ∀ x y z a b c i, R' x y → S' x z → F' x a → F' y b → F' z c → A' x i →
        ∃ u v k j, am_mul Q e o d a u ∧ IntrinsicSum Q b c v ∧ IntrinsicSum Q u v k ∧
          am_mul Q e o d i j ∧ am_mul Q e o t j k := by
  have rd := ad_axis w sq
  have cr := rc_succ (count_one w) two
  obtain ⟨p,rp,_,_,tp,_⟩ := am_inverse w
    (am_star_axis w (rc_self w (rc_succ cr three))) (roc_live w cr three)
  obtain ⟨B',sb,br⟩ := section_image (B:=fun _ => True)
    (hs_action_reverse ck) (fun _ => Iff.rfl) sf
  obtain ⟨C',sc,cs⟩ := section_image (B:=fun _ => True)
    (hs_action_reverse dk) (fun _ => Iff.rfl) sf
  let H' := SectionAdd Q (SectionScale Q e o d F') (SectionAdd Q B' C')
  let A' := SectionScale Q e o d (SectionScale Q e o p H')
  have sa : SectionSpan Q e o (fun _ => True) K A' := by
    intro W col mul add eq
    exact mul d _ rd (mul p _ rp (add _ _ (mul d _ rd (sf W col mul add eq))
      (add _ _ (sb W col mul add eq) (sc W col mul add eq))))
  refine ⟨A',sa,?_⟩
  intro x y z a b c i xy xz fa fb fc ai
  obtain ⟨u,da,_⟩ := am_total w rd a
  obtain ⟨v,bc⟩ := (an_group w).reversible.toProbeSum.total b c
  obtain ⟨k,uv⟩ := (an_group w).reversible.toProbeSum.total u v
  have hk : H' x k := ⟨u,v,⟨a,fa,da⟩,⟨b,c,(br (x:=y) (y:=x) xy b).mp fb,
    (cs (x:=z) (y:=x) xz c).mp fc,bc⟩,uv⟩
  obtain ⟨j,pk,_⟩ := am_total w rp k
  obtain ⟨l,dj,_⟩ := am_total w rd j
  obtain ⟨m,tj,_⟩ := am_total w (ad_axis w tp) j
  have li := particle_section_single w kc two three sa ⟨j,⟨k,hk,pk⟩,dj⟩ ai
  exact ⟨u,v,k,j,da,bc,uv,particle_trace_undo w sq (am_move w dj am_refl am_refl li),
    am_move w tj am_refl am_refl
      (am_congr w (am_compose w tp pk tj) am_one_left am_refl am_refl)⟩

#print axioms particle_trace_undo
#print axioms particle_trace_average
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

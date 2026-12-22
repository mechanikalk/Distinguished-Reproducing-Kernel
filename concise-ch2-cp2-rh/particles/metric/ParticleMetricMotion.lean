import ParticleMetricPair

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

#print axioms particle_metric_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

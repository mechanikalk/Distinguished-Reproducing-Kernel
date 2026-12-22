import ParticleTraceRestrict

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

/-- A trace response determines parity, including for the identically
    zero section. Neither parity is imposed on a proposed decomposition. -/
theorem particle_trace_sign (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (hf : TraceGain Q e o R' S' F' p) :
    ((SameRow Q p r ∨ SameRow Q p g) → SectionGain Q e o F' g e) ∧
    ((SameRow Q p h ∨ SameRow Q p e) → SectionGain Q e o F' g g) := by
  obtain ⟨A',B',sa,sb,eq,even,odd⟩ := particle_trace_parity w kc two three neg sf
  obtain ⟨left,right⟩ := particle_trace_restrict w kc lp two three neg opp ck dk back inv
    sf sa sb eq even odd hf
  obtain ⟨_,_,rh,re,gh,ge⟩ := particle_trace_distinct w two three neg opp
  have disjoint : (SameRow Q p r ∨ SameRow Q p g) → (SameRow Q p h ∨ SameRow Q p e) → False := by
    intro l m
    rcases l with pr|pg
    · exact m.elim (fun ph => rh (am_trans (am_rev pr) ph)) (fun pe => re (am_trans (am_rev pr) pe))
    exact m.elim (fun ph => gh (am_trans (am_rev pg) ph)) (fun pe => ge (am_trans (am_rev pg) pe))
  constructor
  · intro l x y z gx fx
    have zero : ∀ x b, B' x b → SameRow Q b o := by
      intro x b bx
      exact (ro_cases w b).elim (fun bo => bo) (fun live => False.elim (disjoint l (right x b bx live)))
    obtain ⟨a,b,ax,bx,ab⟩ := (eq x z).mp fx
    have az := particle_section_rows w kc sa ax ((rc_add_zero w (zero x b bx)).mp ab)
    obtain ⟨c,ez,cy⟩ := even x y z gx az
    obtain ⟨v,vy⟩ := (particle_span w kc two three sb y).1
    exact ⟨c,ez,(eq y c).mpr ⟨c,v,cy,vy,(rc_add_zero w (zero y v vy)).mpr am_refl⟩⟩
  intro m x y z gx fx
  have zero : ∀ x a, A' x a → SameRow Q a o := by
    intro x a ax
    exact (ro_cases w a).elim (fun ao => ao) (fun live => False.elim (disjoint (left x a ax live) m))
  obtain ⟨a,b,ax,bx,ab⟩ := (eq x z).mp fx
  have bz := particle_section_rows w kc sb bx ((rc_add_zero w (zero x a ax)).mp (an_swap w ab))
  obtain ⟨c,gz,cy⟩ := odd x y z gx bz
  obtain ⟨v,vy⟩ := (particle_span w kc two three sa y).1
  exact ⟨c,gz,(eq y c).mpr ⟨v,c,vy,cy,an_swap w ((rc_add_zero w (zero y v vy)).mpr am_refl)⟩⟩

theorem particle_trace_joint (w : rw_marked Q e o f M D₀ P)
    (ga : SectionGain Q e o A' g d) (gb : SectionGain Q e o B' g d) :
    SectionGain Q e o (SectionAdd Q A' B') g d := by
  intro x y z gx sum
  obtain ⟨a,b,ax,bx,ab⟩ := sum
  obtain ⟨c,da,cy⟩ := ga x y a gx ax
  obtain ⟨i,db,iy⟩ := gb x y b gx bx
  obtain ⟨v,dz,_⟩ := am_total w (ad_axis w da) z
  exact ⟨v,dz,c,i,cy,iy,ag_distrib w ab da db dz⟩

#print axioms particle_trace_sign
#print axioms particle_trace_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

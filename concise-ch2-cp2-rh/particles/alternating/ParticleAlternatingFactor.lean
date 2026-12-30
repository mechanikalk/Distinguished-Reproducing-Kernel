import ParticleCouplingReturn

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

/-- The two exchanged products are the two signed contributions to
    the area of x and y, each multiplied by the same linear reading
    at y. Distribution recovers the whole graph, even at zero area. -/
theorem particle_alternating_factor (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (neg : IntrinsicSum Q e g o)
    (test : Coupling Q e o t K Φ) (pz : PowerSpace Q e o K e Z')
    (gz : SectionProduct Q e o G' Z' (Φ e))
    (fz : SectionProduct Q e o F' Z' (SectionScale Q e o g (Φ f))) :
    ∀ x y a b z, wa Q e f o x y a → Z' y b → (Φ x y z ↔ am_mul Q e o a b z) := by
  have expand := particle_coupling_expand w kc lp two three select first second test
  have gg := sign_unit w neg
  have rg := ad_axis w gg
  intro x y a b z area hit
  have rb := particle_section_aligned w kc pz.1 hit
  obtain ⟨u,v,ru,rv,_,vf,sum⟩ := particle_frame_at w x
  obtain ⟨xu,xv⟩ := ap_coordinates w sum vf ru
  obtain ⟨i,yi,_⟩ := ap_total w y e
  obtain ⟨j,yj,_⟩ := ap_total w y f
  obtain ⟨c,ec⟩ := (particle_span w kc two three (test.2.1 e) y).1
  obtain ⟨d,fd⟩ := (particle_span w kc two three (test.2.1 f) y).1
  obtain ⟨_,gd,_⟩ := am_total w rg d
  obtain ⟨n,gi,_⟩ := am_total w rg i
  have jb := gz y j b c ((second y j).mpr yj) hit ec
  have ib := fz y i b _ ((first y i).mpr yi) hit ⟨d,fd,gd⟩
  have bn := raq_cross w gi (aq_comm w ib rb) (particle_trace_undo w gg gd)
  obtain ⟨p,uj,_⟩ := am_total w ru j
  obtain ⟨q,vn,_⟩ := am_total w rv n
  obtain ⟨s,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  have left := wa_scale w (wa_second w yj) (am_one_right w ru) uj
  have right := wa_scale w (wa_flip w (wa_first w yi) ((an_left w neg).mp gi)) vf vn
  have whole := wa_add w left right sum pq
  obtain ⟨l,uc,_⟩ := am_total w ru c
  obtain ⟨k,vd,_⟩ := am_total w rv d
  obtain ⟨m,sb,_⟩ := am_total w (wa_aligned w whole) b
  have lk := ag_distrib w pq (raq_cross w uj (aq_comm w jb rb) uc)
    (raq_cross w vn bn vd) (aq_comm w sb rb)
  have value := (expand x y m).mpr ⟨u,v,(first x u).mpr xu,(second x v).mpr xv,
    l,k,⟨c,ec,uc⟩,⟨d,fd,vd⟩,lk⟩
  have ab := am_move w sb (wa_unique w whole area) am_refl am_refl
  exact ⟨fun out => am_move w ab am_refl am_refl
      (particle_section_single w kc two three (test.2.1 x) value out),
    fun mul => particle_section_rows w kc (test.2.1 x) value (am_congr w ab mul am_refl am_refl)⟩

#print axioms particle_alternating_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

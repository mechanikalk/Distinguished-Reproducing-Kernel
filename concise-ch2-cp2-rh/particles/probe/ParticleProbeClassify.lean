import ParticleProbeSlice
import ParticleProbeDecide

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

/-- On the entire two-input table ask for a common census value of
    the products with the first reading. No order, scalar or splitting
    of the table is part of that question. -/
theorem particle_probe_classify (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (tl : am_mul Q e o t l g) (tp : am_mul Q e o t p r)
    (kr : TableAction K R') (ks : TableAction K S')
    (diff : ¬ SameRow Q g r)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (pf : PowerSpace Q e o K e F')
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B')
    (ax : A' x e) (bx : B' x e)
    (ar : TraceGain Q e o R' S' A' g) (br : TraceGain Q e o R' S' B' r)
    (apart : ¬ SameRow Q p l)
    (coupled : Coupling Q e o t K Φ)
    (active : ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) :
    let probe := fun (Φ : X → X → X → Prop) (q : X) =>
      ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
        CensusGain Q e o K R' S' C' q
    ∀ q, probe Φ q ↔
      (SameRow Q q l ∧ ∀ y, Φ f y o) ∨ (SameRow Q q p ∧ ∀ y, Φ e y o) := by
  intro probe q
  have slice := ((select Φ).mp coupled).1
  have prepare := particle_probe_slice w kc lp two three select first second pf pa pb ff fg coupled
  have read {d h : X} {C' : X → X → Prop} := particle_probe_decide (d:=d) (h:=h) (C':=C') w kc lp two three four neg tl tp kr ks diff pa pb ax bx ar br
  have row := coupled.2.1
  constructor
  · intro answer
    have forced : ∀ y, (SameRow Q q l ∨ Φ e y o) ∧ (SameRow Q q p ∨ Φ f y o) := by
      intro y
      obtain ⟨d,yd⟩ := (particle_span w kc two three (row e) y).1
      obtain ⟨h,yh⟩ := (particle_span w kc two three (row f) y).1
      obtain ⟨_,_,_,all⟩ := prepare y d h yd yh
      obtain ⟨C',prod,gain⟩ := answer y
      have sc : SectionSpan Q e o (fun _ => True) K C' := by
        obtain ⟨_,_,_,_,jm,_⟩ := gain
        exact jm.1.1
      have pc : PowerSpace Q e o K r C' :=
        ⟨sc,particle_product_power w kc two three pf (slice y) sc prod two⟩
      obtain ⟨left,right⟩ := (read (particle_section_aligned w kc (row e) yd)
        (particle_section_aligned w kc (row f) yh) pc (all C' pc prod)).1 q gain
      constructor
      · rcases left with ql|zero
        · exact .inl ql
        exact .inr (particle_section_rows w kc (row e) yd zero)
      rcases right with qp|zero
      · exact .inl qp
      exact .inr (particle_section_rows w kc (row f) yh zero)
    have which : SameRow Q q l ∨ SameRow Q q p := by
      obtain ⟨u,y,z,uy,nz⟩ := active
      obtain ⟨i,j,fi,gj,⟨a,b,⟨d,yd,id⟩,⟨h,yh,jh⟩,ab⟩⟩ :=
        (particle_coupling_expand w kc lp two three select first second coupled u y z).mp uy
      obtain ⟨left,right⟩ := forced y
      rcases left with ql|yo
      · exact .inl ql
      rcases right with qp|yz
      · exact .inr qp
      have ao := (am_zero w id).mpr (.inr (particle_section_single w kc two three (row e) yd yo))
      have bo := (am_zero w jh).mpr (.inr (particle_section_single w kc two three (row f) yh yz))
      exact False.elim (nz (am_trans (am_rev ((rc_add_zero w bo).mp ab)) ao))
    rcases which with ql|qp
    · refine .inl ⟨ql,?_⟩
      intro y
      rcases (forced y).2 with qp|zero
      · exact False.elim (apart (am_trans (am_rev qp) ql))
      exact zero
    refine .inr ⟨qp,?_⟩
    intro y
    rcases (forced y).1 with ql|zero
    · exact False.elim (apart (am_trans (am_rev qp) ql))
    exact zero
  intro side y
  obtain ⟨d,yd⟩ := (particle_span w kc two three (row e) y).1
  obtain ⟨h,yh⟩ := (particle_span w kc two three (row f) y).1
  obtain ⟨C',pc,prod,all⟩ := prepare y d h yd yh
  have use := read (particle_section_aligned w kc (row e) yd)
    (particle_section_aligned w kc (row f) yh) pc (all C' pc prod)
  refine ⟨C',prod,?_⟩
  rcases side with ⟨ql,zero⟩|⟨qp,zero⟩
  · exact use.2.1 q ql (particle_section_single w kc two three (row f) yh (zero y))
  exact use.2.2 q qp (particle_section_single w kc two three (row e) yd (zero y))

#print axioms particle_probe_classify
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

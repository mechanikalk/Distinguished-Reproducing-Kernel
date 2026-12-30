import ParticleCompositionReturn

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

/-- A nonidentity cube root fixes precisely the sum of the constant
    and cubic parts. On each scalar ray, invariance forces the linear
    and quadratic readings separately to vanish. -/
theorem particle_center_fixed (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mm : am_mul Q e o m m n) (mn : am_mul Q e o m n e)
    (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) :
    ∀ F', SectionSpan Q e o (fun _ => True) K F' →
      ∃ A' B' C' D', PowerSpace Q e o K o A' ∧ PowerSpace Q e o K e B' ∧
        PowerSpace Q e o K r C' ∧ PowerSpace Q e o K t D' ∧ RayParts Q e o F' A' B' C' D' ∧
        (SectionMove (am_mul Q e o m) F' F' ↔
          (∀ x z, B' x z → SameRow Q z o) ∧ (∀ x z, C' x z → SameRow Q z o)) ∧
        (SectionMove (am_mul Q e o m) F' F' ↔ Equivalent F' (SectionAdd Q A' D')) := by
  intro F' sf
  obtain ⟨A',B',C',D',sa,sb,sc,sd,pa,pb,pc,pd,parts,sum,_⟩ :=
    (particle_direct_sum w kc two three).1 F' sf
  let fixed := SectionMove (am_mul Q e o m) F' F'
  let zero := fun J' : X → X → Prop => ∀ x z, J' x z → SameRow Q z o
  have vanish : fixed → zero B' ∧ zero C' := by
    intro move
    have kill : ∀ {i u v}, (¬ SameRow Q i e) → am_mul Q e o e u v →
        am_mul Q e o i u v → SameRow Q u o := by
      intro i u v diff eu iu
      rcases ro_cases w u with blank|live
      · exact blank
      exact (diff (particle_action_cancel w live iu eu)).elim
    have atZero : ∀ x, B' x o ∧ C' x o := by
      intro x
      obtain ⟨_,a,b,c,d,ray⟩ := particle_span w kc two three sf x
      obtain ⟨y,mx,_⟩ := am_total w (ad_axis w mm) x
      obtain ⟨_,mb,_⟩ := am_total w (ad_axis w mm) b
      obtain ⟨_,nc,_⟩ := am_total w (ad_axis w (am_reverse w mn)) c
      have dilated := particle_dilate_law w ray mx mm mn mb nc am_one_left
      have unchanged : RayLaw Q e o F' y a b c d := by
        intro s u z sy fz
        obtain ⟨v,sx,_⟩ := am_total w (ad_axis w sy) x
        exact ray s v z sx ((move (raq_cross w sx mx sy) z).mpr fz)
      obtain ⟨_,bb,cc,_⟩ := particle_law_unique w kc two three sf unchanged dilated
      have eb := am_move w (am_one_left (e:=e) (o:=o)) am_refl am_refl bb
      have ec := am_move w (am_one_left (e:=e) (o:=o)) am_refl am_refl cc
      obtain ⟨_,bx,cx,_⟩ := parts x a b c d ray
      exact ⟨particle_section_rows w kc sb bx (kill me eb mb),
        particle_section_rows w kc sc cx (kill ne ec nc)⟩
    exact ⟨fun x _ bx => particle_section_single w kc two three sb bx (atZero x).1,
      fun x _ cx => particle_section_single w kc two three sc cx (atZero x).2⟩
  have reduce : zero B' ∧ zero C' → Equivalent F' (SectionAdd Q A' D') := by
    rintro ⟨zb,zc⟩ x z
    refine (sum x z).trans ?_
    constructor
    · rintro ⟨u,v,⟨a,c,ax,cx,ac⟩,⟨b,d,bx,dx,bd⟩,uv⟩
      have au := (rc_add_zero w (zc x c cx)).mp ac
      have dv := (rc_add_zero w (zb x b bx)).mp (an_swap w bd)
      exact ⟨u,v,particle_section_rows w kc sa ax au,particle_section_rows w kc sd dx dv,uv⟩
    rintro ⟨a,d,ax,dx,ad⟩
    obtain ⟨b,bx⟩ := (particle_span w kc two three sb x).1
    obtain ⟨c,cx⟩ := (particle_span w kc two three sc x).1
    exact ⟨a,d,⟨a,c,ax,cx,(rc_add_zero w (zc x c cx)).mpr am_refl⟩,
      ⟨b,d,bx,dx,an_swap w ((rc_add_zero w (zb x b bx)).mpr am_refl)⟩,ad⟩
  have keep : Equivalent F' (SectionAdd Q A' D') → fixed := by
    intro eq
    have rm := ad_axis w mm
    have cube := rpow_succ (rpow_succ (rpow_one w rm) two mm) three mn
    have gain := particle_trace_joint w (particle_power_gain w pa (rpow_zero rm))
      (particle_power_gain w pd cube)
    intro u v uv z
    refine (particle_factor_read w kc two three sf (R':=am_mul Q e o m)).mpr ?_ uv z
    intro x y a b xy ax by'
    obtain ⟨_,ea,fy⟩ := gain x y a xy ((eq x a).mp ax)
    exact am_trans (am_congr w am_one_left ea am_refl am_refl)
      (particle_section_single w kc two three sf ((eq y _).mpr fy) by')
  exact ⟨A',B',C',D',⟨sa,pa⟩,⟨sb,pb⟩,⟨sc,pc⟩,⟨sd,pd⟩,parts,
    ⟨vanish,fun z => keep (reduce z)⟩,⟨fun h => reduce (vanish h),keep⟩⟩

#print axioms particle_center_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

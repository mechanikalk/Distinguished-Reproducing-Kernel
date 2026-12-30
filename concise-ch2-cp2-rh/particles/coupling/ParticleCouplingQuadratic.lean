import ParticleCenterReturn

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

/-- On a scalar ray the four coefficients respond by one, m, n and
    one. A nonidentity gain therefore singles out a single power.
    Compare the two actions on each coefficient before transporting
    that power to an arbitrary scalar. A zero coefficient needs no
    cancellation. -/
theorem particle_coupling_orders (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mm : am_mul Q e o m m n) (mn : am_mul Q e o m n e)
    (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) (diff : ¬ SameRow Q m n) :
    (∀ G', SectionSpan Q e o (fun _ => True) K G' →
      (MotionGain Q e o (am_mul Q e o m) G' m ↔ PowerSpace Q e o K e G')) ∧
    (∀ G', SectionSpan Q e o (fun _ => True) K G' →
      (MotionGain Q e o (am_mul Q e o m) G' n ↔ PowerSpace Q e o K r G')) := by
  have rm := ad_axis w mm
  have force : ∀ {j h}, rpow_at Q e o m j h → (¬ SameRow Q h e) →
      (SameRow Q h m → SameRow Q j e) → (SameRow Q h n → SameRow Q j r) →
      ∀ G', SectionSpan Q e o (fun _ => True) K G' →
        (MotionGain Q e o (am_mul Q e o m) G' h ↔ PowerSpace Q e o K j G') := by
    intro j h mh he linear quadratic G' sg
    constructor
    · intro gain
      refine ⟨sg,?_⟩
      intro s x y z sx gx
      obtain ⟨a,b,c,d,ray⟩ := (particle_span w kc two three sg x).2
      obtain ⟨v,mx,_⟩ := am_total w rm x
      obtain ⟨_,mb,_⟩ := am_total w rm b
      obtain ⟨_,nc,_⟩ := am_total w (ad_axis w (am_reverse w mn)) c
      have input := particle_dilate_law w ray mx mm mn mb nc am_one_left
      have rh := rpow_axis w mh
      obtain ⟨A,ha,_⟩ := am_total w rh a
      obtain ⟨B,hb,_⟩ := am_total w rh b
      obtain ⟨C,hc,_⟩ := am_total w rh c
      obtain ⟨D,hd,_⟩ := am_total w rh d
      have output : RayLaw Q e o G' v A B C D := by
        intro l u p lv gu
        obtain ⟨i,lx,_⟩ := am_total w (ad_axis w lv) x
        obtain ⟨q,gi⟩ := (particle_span w kc two three sg i).1
        exact particle_ray_scale w (ray l i q lx gi) ha hb hc hd
          (gain i u q p (raq_cross w lx mx lv) gi gu)
      obtain ⟨aa,bb,cc,dd⟩ := particle_law_unique w kc two three sg output input
      have rs := ad_axis w sx
      obtain ⟨p,rp,sp,_⟩ := rpow_total w rs (rpow_count mh)
      have carry : ∀ {i u v q k}, am_mul Q e o h u v → am_mul Q e o i u v →
          (SameRow Q h i → SameRow Q q p) → am_mul Q e o q u k → am_mul Q e o p u k := by
        intro i u v q k hu iu same qu
        rcases ro_cases w u with uo|live
        · exact am_move w (am_zero_right w rp) am_refl (am_rev uo)
            (am_rev ((am_zero w qu).mpr (.inr uo)))
        exact am_move w qu (same (particle_action_cancel w live hu iu)) am_refl am_refl
      obtain ⟨i,ss,_⟩ := am_total w rs s
      obtain ⟨q,si,_⟩ := am_total w rs i
      have one := rpow_one w rs
      have sq := rpow_succ one two ss
      obtain ⟨_,sb,_⟩ := am_total w rs b
      obtain ⟨_,ic,_⟩ := am_total w (rpow_axis w sq) c
      obtain ⟨_,qd,_⟩ := am_total w (am_closed w si (rpow_axis w sq)) d
      have pa := carry (am_move w ha am_refl am_refl aa) am_one_left
        (fun eq => (he eq).elim) am_one_left
      have pb := carry (am_move w hb am_refl am_refl bb) mb
        (fun eq => am_rev (rpow_congr w sp one am_refl (linear eq))) sb
      have pc := carry (am_move w hc am_refl am_refl cc) nc
        (fun eq => am_rev (rpow_congr w sp sq am_refl (quadratic eq))) ic
      have pd := carry (am_move w hd am_refl am_refl dd) am_one_left
        (fun eq => (he eq).elim) qd
      obtain ⟨_,pz,_⟩ := am_total w rp z
      obtain ⟨u,gy⟩ := (particle_span w kc two three sg y).1
      have scaled := particle_ray_scale w (ray e x z am_one_left gx) pa pb pc pd pz
      have moved := particle_dilate_law w ray sx ss si sb ic qd e y u am_one_left gy
      exact ⟨p,u,sp,am_move w pz am_refl am_refl (particle_ray_same w scaled moved),gy⟩
    intro pg
    exact particle_joint_scalar_gain w kc two three (R':=am_mul Q e o m)
      (a:=m) (fun _ _ => Iff.rfl) pg mh
  have one := rpow_one w rm
  exact ⟨force one me (fun _ => am_refl) (fun eq => (diff eq).elim),
    force (rpow_succ one two mm) ne (fun eq => (diff (am_rev eq)).elim) (fun _ => am_refl)⟩

theorem particle_coupling_linear (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mm : am_mul Q e o m m n) (mn : am_mul Q e o m n e)
    (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) (diff : ¬ SameRow Q m n) :
    ∀ G', SectionSpan Q e o (fun _ => True) K G' →
      (MotionGain Q e o (am_mul Q e o m) G' m ↔ PowerSpace Q e o K e G') :=
  (particle_coupling_orders w kc two three mm mn me ne diff).1

theorem particle_coupling_quadratic (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mm : am_mul Q e o m m n) (mn : am_mul Q e o m n e)
    (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) (diff : ¬ SameRow Q m n) :
    ∀ G', SectionSpan Q e o (fun _ => True) K G' →
      (MotionGain Q e o (am_mul Q e o m) G' n ↔ PowerSpace Q e o K r G') :=
  (particle_coupling_orders w kc two three mm mn me ne diff).2

#print axioms particle_coupling_orders
#print axioms particle_coupling_linear
#print axioms particle_coupling_quadratic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import ParticleSpan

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

/-- Recover the outer multiplication in a two-step evaluation. -/
theorem particle_reassociate (w : rw_marked Q e o f M D₀ P)
    (ab : am_mul Q e o a b c) (bx : am_mul Q e o b x y) (cx : am_mul Q e o c x z) :
    am_mul Q e o a y z := by
  obtain ⟨_,ay,_⟩ := am_total w (ad_axis w ab) y
  exact am_move w ay am_refl am_refl (am_rev (am_assoc w ab bx cx ay))

/-- Apply a second displacement to the same input. Moving the
    first displacement through the two pairs gives its successive
    powers on the four coefficients. This includes a zero factor. -/
theorem particle_dilate (w : rw_marked Q e o f M D₀ P)
    (rr : am_mul Q e o r r u) (ru : am_mul Q e o r u v)
    (rb : am_mul Q e o r b B) (uc : am_mul Q e o u c C) (vd : am_mul Q e o v d D)
    (rs : Aligned Q e s) (sr : am_mul Q e o s r h)
    (read : RayValue Q e o h a b c d z) : RayValue Q e o s a B C D z := by
  obtain ⟨_,i,j,g,l,k,hh,ic,id',ai,bj,hl,gk⟩ := read
  obtain ⟨t,ss,_⟩ := am_total w rs s
  obtain ⟨_,tu,_⟩ := am_total w (am_closed w ss rs) u
  have eq := am_congr w hh (aq_quad w ss rr sr sr tu) am_refl am_refl
  have tC := particle_reassociate w tu uc (am_move w ic eq am_refl am_refl)
  obtain ⟨_,ud,_⟩ := am_total w (ad_axis w uc) d
  have td := particle_reassociate w tu ud (am_move w id' eq am_refl am_refl)
  have rd := particle_reassociate w ru ud vd
  obtain ⟨_,rj,_⟩ := am_total w (ad_axis w rr) j
  obtain ⟨_,rl,_⟩ := am_total w (ad_axis w rr) l
  exact ⟨t,i,_,g,_,k,ss,tC,raq_cross w rd td rj,ai,ag_distrib w bj rb rj rl,
    particle_reassociate w sr rl hl,gk⟩

theorem particle_dilate_law (w : rw_marked Q e o f M D₀ P) (law : RayLaw Q e o F' x a b c d)
    (rx : am_mul Q e o r x y)
    (rr : am_mul Q e o r r u) (ru : am_mul Q e o r u v)
    (rb : am_mul Q e o r b B) (uc : am_mul Q e o u c C) (vd : am_mul Q e o v d D) :
    RayLaw Q e o F' y a B C D := by
  intro s j z sy val
  have rs := ad_axis w sy
  obtain ⟨h,sr,_⟩ := am_total w rs r
  exact particle_dilate w rr ru rb uc vd rs sr (law h j z (am_compose w sr rx sy) val)

#print axioms particle_reassociate
#print axioms particle_dilate
#print axioms particle_dilate_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

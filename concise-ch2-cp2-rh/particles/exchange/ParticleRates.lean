import ParticleRectangle
import ParticleTransferTest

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

variable {D₁ D₂ U₃ D₃ : X}

/-- Both directions count the opposite shell paired with one and
    the same marking shell. The three marking shells are unknown.
    Their single counts must carry the measured transfers. -/
def ReportRates (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    (r t U₁ D₁ U₂ D₂ U₃ D₃ : X) : Prop :=
  ∃ i j n a b c, rc_count Q e o i ∧ rc_count Q e o j ∧ rc_count Q e o n ∧
    IntrinsicSum Q i e a ∧ IntrinsicSum Q j e b ∧ IntrinsicSum Q n e c ∧
    TransferTest Q e o K r t a b c ∧
    ReportRectangle Q e o e i U₁ ∧ ReportRectangle Q e o o i D₁ ∧
    ReportRectangle Q e o r j U₂ ∧ ReportRectangle Q e o e j D₂ ∧
    ReportRectangle Q e o t n U₃ ∧ ReportRectangle Q e o r n D₃

/-- A single-count reading is determined before pairing reports. -/
theorem particle_single_count (w : rw_marked Q e o f M D₀ P)
    (ci : rc_count Q e o i) (ia : IntrinsicSum Q i e a) :
    ∀ b, rc_count Q e o b →
      ((∀ x, rc_count Q e o x → (ShellProjection Q e o i x ↔ ro_less Q e o x b)) ↔
        SameRow Q b a) := by
  intro b cb
  have read := fun x (cx : rc_count Q e o x) => (thermal_projection_count w ci cx (an_swap w ia)).1
  constructor
  · intro cut
    exact thermal_index_cut w cb (rc_succ ci ia) (fun x cx => (cut x cx).symm.trans (read x cx))
  intro same x cx
  exact (read x cx).trans ⟨fun lt => ro_lt_rows w lt am_refl (am_rev same),
    fun lt => ro_lt_rows w lt am_refl same⟩

/-- No marking shell or directed rate is supplied to the test. -/
theorem particle_report_rates (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (rt : am_mul Q e o r t U) :
    ReportRates Q e o K r t U₁ D₁ U₂ D₂ U₃ D₃ ↔
      SameRow Q U₁ U ∧ SameRow Q D₁ t ∧ SameRow Q U₂ U ∧
      SameRow Q D₂ k ∧ SameRow Q U₃ k ∧ SameRow Q D₃ t := by
  have law := an_group w
  have oe := (law.reversible.toProbeSum.zero (ra_origin w) e).1
  have co : rc_count Q e o o := rc_null am_refl
  have ce := count_one w
  have cr := rc_succ ce two
  have ct := rc_succ cr three
  have tr := aq_comm w rt (am_star_axis w (rc_self w ct))
  obtain ⟨_,rr,_⟩ := am_total w (ad_axis w rt) r
  have rr' := am_move w rr am_refl am_refl
    (law.single (ad_right w law two am_one_left am_one_left rr) (az_rotate w three two four))
  have ke := am_one_right w (am_star_axis w (rc_self w (rc_succ ct four)))
  have te := am_one_right w (ad_axis w tr)
  constructor
  · rintro ⟨i,j,n,a,b,c,ci,cj,cn,ia,jb,nc,test,up,down,next,back,last,rev⟩
    obtain ⟨at',br,ce'⟩ := (particle_transfer_test w kc lp two three).mp test
    have it := (ag_rows w am_refl am_refl at').mp ia
    have jr := (ag_rows w am_refl am_refl br).mp jb
    have ne := (ag_rows w am_refl am_refl ce').mp nc
    exact ⟨(particle_rectangle w ce ci two it rt).mp up,
      (particle_rectangle w co ci oe it am_one_left).mp down,
      (particle_rectangle w cr cj three jr tr).mp next,
      (particle_rectangle w ce cj two jr rr').mp back,
      (particle_rectangle w ct cn four ne ke).mp last,
      (particle_rectangle w cr cn three ne te).mp rev⟩
  rintro ⟨up,down,next,back,last,rev⟩
  exact ⟨r,e,o,t,r,e,cr,ce,co,three,two,oe,particle_transfer_row w kc lp two three,
    (particle_rectangle w ce cr two three rt).mpr up,
    (particle_rectangle w co cr oe three am_one_left).mpr down,
    (particle_rectangle w cr ce three two tr).mpr next,
    (particle_rectangle w ce ce two two rr').mpr back,
    (particle_rectangle w ct co four oe ke).mpr last,
    (particle_rectangle w cr co three oe te).mpr rev⟩

#print axioms ReportRates
#print axioms particle_single_count
#print axioms particle_report_rates
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

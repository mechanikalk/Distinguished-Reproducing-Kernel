import AbcSpanIndex
import AbcSpanReady

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {F H : X}

/-- One factor per distinct prime supplies the same allowance for
    all scales of this particular sum. -/
def AbcSpanTest (Q : X → X → Prop) (e o a b c r l d F : X) : Prop :=
  ∃ j u h, CountLength Q e o r j ∧ rpow_at Q e o F j u ∧ am_mul Q e o u r h ∧
    AbcPowerRoom Q e o a b c l d h

def AbcSpanAll (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ l d, rc_count Q e o l → (¬ SameRow Q l o) → IntrinsicSum Q l e d →
    ∃ F, rc_count Q e o F ∧ (¬ SameRow Q F o) ∧
      ∀ a b c n r, AbcPoint Q e o a b c n r → AbcSpanTest Q e o a b c r l d F

/-- The next degree permits a fixed extra factor per distinct prime, even on the
    smaller summand. H is selected before any sum or scale. -/
theorem abc_span_uniform (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (kl : IntrinsicSum Q k e l) (ld : IntrinsicSum Q l e d)
    (hF : rc_count Q e o F) (nF : ¬ SameRow Q F o) :
    ∃ H, rc_count Q e o H ∧ (¬ SameRow Q H o) ∧
      ∀ a b c n r, AbcPoint Q e o a b c n r →
        AbcSpanTest Q e o a b c r l d F → AbcEstimate Q e o c r k H := by
  have hl := rc_succ hk kl
  have hd := rc_succ hl ld
  obtain ⟨m,hm,kd⟩ := cd_mul w hk hd
  obtain ⟨H,hH,nH,all⟩ := abc_per_prime w hF nF hm
  refine ⟨H,hH,nH,?_⟩
  rintro a b c n r point ⟨j,u,h,len,Fj,ur,room⟩
  obtain ⟨hc,nc,hn,nn,hr,nr,_⟩ := abc_positive w point
  have hh := count_mul w (abc_power_count w hF Fj) hr ur
  have nh := aq_live w ur (abc_power_live w hF nF Fj) nr
  obtain ⟨x,cl,_⟩ := abc_power w hc nc hl
  obtain ⟨y,hy,_⟩ := abc_power w hh nh hd
  exact abc_span_index w hh nh hc nc hr nr hH nH hk kl ld kd cl hy
    (abc_span_room w point hl ld hh room cl hy)
    (all n r j u h hn nn point.2.2.2.2.2.2.2 len Fj ur)

theorem abc_span_iff (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ AbcSpanAll Q e o := by
  constructor
  · intro all l d hl nl ld
    obtain ⟨H,hH,nH,lim⟩ := all l hl nl
    obtain ⟨F,hF,dH⟩ := cd_mul w (rc_succ hl ld) hH
    have nF := aq_live w dH (roc_live w hl ld) nH
    refine ⟨F,hF,nF,?_⟩
    intro a b c n r point
    obtain ⟨_,_,_,_,hr,nr,_⟩ := abc_positive w point
    obtain ⟨j,len⟩ := tally_exists w (length_weight w) hr nr
    obtain ⟨u,Fj,hu,_⟩ := abc_power w hF nF (tally_output w (length_weight w) len)
    obtain ⟨h,_,ur⟩ := cd_mul w hu hr
    exact ⟨j,u,h,len,Fj,ur,abc_span_forward w point hl ld hH nH
      (fun x y z => lim a b c n r x y z point) dH len Fj ur⟩
  intro all k hk _
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,kl⟩ := plus k e
  obtain ⟨d,ld⟩ := plus l e
  obtain ⟨F,hF,nF,test⟩ := all l d (rc_succ hk kl) (roc_live w hk kl) ld
  obtain ⟨H,hH,nH,lim⟩ := abc_span_uniform w hk kl ld hF nF
  exact ⟨H,hH,nH,fun a b c n r x y z point =>
    lim a b c n r point (test a b c n r point) x y z⟩

#print axioms AbcSpanTest
#print axioms AbcSpanAll
#print axioms abc_span_uniform
#print axioms abc_span_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

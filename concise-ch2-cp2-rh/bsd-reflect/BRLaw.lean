import BRGenerate
import BRDual
import BRRead
import BRValue
import BRSide

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {g h A B E F G H J N R S T U V W Y Z : X}

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- The reflected abscissa uses the same parameter d as the anchor.
    At this abscissa test generation and the measured change separately. -/
def BRLaw (Q : X → X → Prop) (e o i p n q j d k V h F A J : X) : Prop :=
  ((∃ Y, BJPoint Q e o k d Y) ↔ BPSquare Q e o h) ∧
  ((∃ Y, BJPoint Q e o k d Y) ↔ ∃ B, BZDual Q e o A J V B) ∧
  ∀ Y, (BJPoint Q e o k d Y ↔ BHOne Q e o d Y k V) ∧
    (∀ B, IntrinsicSum Q Y Y B → (BJPoint Q e o k d Y ↔ BZDual Q e o A J V B)) ∧
    (∀ r, am_mul Q e o F r Y →
      (BJPoint Q e o k d Y ↔ ZRational Q e o r ∧ am_mul Q e o r r h) ∧
      ∀ C, HVSequence Q e o i p C → ∀ s a b, Aligned Q e s →
        Aligned Q e a → ¬ SameRow Q a o → Aligned Q e b → ¬ SameRow Q b o →
        (BRRead Q e o n q j h C s a b r ↔ BSDOrderOne Q o C s ∧ BHOne Q e o d Y k V)) ∧
    (BJPoint Q e o k d Y → ∀ C, HVSequence Q e o i p C →
      ∀ s t, Aligned Q e s → BSDOrderOne Q o C s → Aligned Q e t → ¬ SameRow Q t o →
      ∀ x a U, am_mul Q e o h x a → BJPoint Q e o k a U →
        (BHReach Q e o d Y k a U ↔ BJGap Q e o C s t x))

theorem br_law (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (prime : CountPrime Q e o n)
    (old : hs_cube Q e o n c) (Wn : IntrinsicSum Q W n o)
    (first : BJPoint Q e o c e q) (loop : BRLoop Q e o n c) (gen : BHOne Q e o n j c W)
    (reach : ∀ x U, BJPoint Q e o c x U → (BHReach Q e o n j c x U ↔ BJTrace Q e o K L i p x))
    (hd : ZRational Q e o d) (nd : ¬ SameRow Q d o) (cube : hs_cube Q e o d k)
    (Vd : IntrinsicSum Q V d o) (hn : am_mul Q e o h n d)
    (dd : IntrinsicSum Q d d F) (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J) :
    BRLaw Q e o i p n q j d k V h F A J := by
  have value := fun {r Y} (fr : am_mul Q e o F r Y) =>
    br_value w two nn old gen.2.1 hd nd cube hn dd fr
  have dual := fun {Y B} (yy : IntrinsicSum Q Y Y B) => br_dual w two en hd cube qd Ad Vd yy
  have scales : ∀ Y, BJPoint Q e o k d Y →
      ∃ r b, BRScale Q e o n c d k r h b ∧ am_mul Q e o b j Y := by
    intro Y pt
    obtain ⟨r,t,b,hr,nr,rr,rt,tn,bj⟩ := br_slope w two nn hd nd cube pt
    have th := ho_cancel w prime.2.1 tn hn
    exact ⟨r,b,⟨hr,nr,am_move w rr am_refl am_refl th,am_move w rt am_refl th am_refl,
      hn,old,cube⟩,bj⟩
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · rintro ⟨Y,pt⟩
    obtain ⟨r,b,ch,_⟩ := scales Y pt
    exact ⟨r,ch.1,ch.2.2.1⟩
  · rintro ⟨r,hr,rr⟩
    obtain ⟨Y,fr,_⟩ := am_total w (zr_axis w (zr_add w hd hd dd)) r
    exact ⟨Y,(value fr).mpr ⟨hr,rr⟩⟩
  · rintro ⟨Y,pt⟩
    obtain ⟨B,yy⟩ := (an_group w).reversible.toProbeSum.total Y Y
    exact ⟨B,(dual yy).mp pt⟩
  · rintro ⟨B,pt⟩
    obtain ⟨Y,ny⟩ := by_div w (ad_axis w nn) prime.2.1 B
    exact ⟨Y,(dual ((ri_double w two).mp ny)).mpr pt⟩
  intro Y
  have one : BJPoint Q e o k d Y ↔ BHOne Q e o d Y k V := by
    refine ⟨?_,fun result => result.2.1⟩
    intro pt
    obtain ⟨_,_,ch,bj⟩ := scales Y pt
    exact br_generate w ch two en nn Wn first loop gen Vd bj nd
  refine ⟨one,fun _ yy => dual yy,?_,?_⟩
  · intro r fr
    refine ⟨value fr,?_⟩
    intro C seq s a b rs ra na rb nb
    have read := br_read (r:=r) w kc lc hi hp pn two en nn prime old gen.2.1 first
      (ad_axis w hn) seq rs ra na rb nb
    have genEq := (value fr).symm.trans one
    exact read.trans ⟨fun h => ⟨h.1,genEq.mp h.2⟩,fun h => ⟨h.1,genEq.mpr h.2⟩⟩
  intro pt C seq s t rs order rt nt x a U hx target
  obtain ⟨_,_,ch,bj⟩ := scales Y pt
  exact br_side w kc lc hi hp pn two en nn loop gen.2.1 reach ch bj seq rs order rt nt hx target

#print axioms BRLaw
#print axioms br_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

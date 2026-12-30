import BPScale
import RHIndexPair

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


variable {I : X → Prop} {H : (X → X → Prop) → X → Prop}

/-- Clear a finite enumeration of rational rows. The supplied
    summation is only used for its insertion rule. -/
theorem bp_list (w : rw_marked Q e o f M D P) (items : IndexSum Q o I H)
    (rat : ∀ x, I x → ZRational Q e o x) :
    ∃ d, rc_count Q e o d ∧ ¬ SameRow Q d o ∧
      ∀ x, I x → ∃ u, am_mul Q e o d x u ∧ Whole Q e o u := by
  refine items (fun S _ => (∀ x, S x → ZRational Q e o x) →
    ∃ d, rc_count Q e o d ∧ ¬ SameRow Q d o ∧
      ∀ x, S x → ∃ u, am_mul Q e o d x u ∧ Whole Q e o u)
    (fun _ => ⟨e,count_one w,am_one_live w,fun _ no => no.elim⟩) ?_ rat
  intro S F i ih _ all
  obtain ⟨d,hd,nd,clear⟩ := ih (fun x hx => all x (.inl hx))
  obtain ⟨b,a,hb,nb,ha,bi⟩ := all i (.inr rfl)
  obtain ⟨t,ht,db⟩ := cd_mul w hd hb
  refine ⟨t,ht,aq_live w db nd nb,?_⟩
  rintro x (old|rfl)
  · obtain ⟨v,dv,hv⟩ := clear x old
    obtain ⟨u,bu,_⟩ := am_total w (cd_axis w hb) v
    exact ⟨u,am_compose w (aq_comm w db (cd_axis w hb)) dv bu,whole_mul w (.inl hb) hv bu⟩
  obtain ⟨u,du,_⟩ := am_total w (cd_axis w hd) a
  exact ⟨u,am_compose w db bi du,whole_mul w (.inl hd) ha du⟩

/-- Every proposed nonzero scale fails on a single visit for both
    readings. Thus no finite enumeration of rational rows covers
    even the square traces obtained by repeated contact. -/
def BPInfinite (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i p n q c : X) : Prop :=
  (∀ d, rc_count Q e o d → ¬ SameRow Q d o → BPOutside Q e o K L i p n q c d) ∧
  ∀ (I : X → Prop) (H : (X → X → Prop) → X → Prop), IndexSum Q o I H →
    (∀ x, I x → ZRational Q e o x) →
    ∃ x y t, BPVisit Q e o n q c x y ∧ ZRational Q e o x ∧ ZRational Q e o y ∧
      FibrePoint Q e o c x y ∧ BPFromContact Q e o c x ∧ BPTrace Q e o K L i p x t ∧
      ZRational Q e o t ∧ ro_positive Q e o t ∧ BPSquare Q e o t ∧
      ∀ u, I u → ¬ SameRow Q x u ∧ ¬ SameRow Q t u

theorem bp_infinite (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (prime : CountPrime Q e o n) (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (cube : hs_cube Q e o n c) (ept : FibrePoint Q e o c e q) :
    BPInfinite Q e o K L i p n q c := by
  have scale := fun d => bp_scale (d:=d) w kc lc hi hp pn two en curve prime nn cube ept
  refine ⟨scale,?_⟩
  intro I H sum rat
  obtain ⟨d,hd,nd,clear⟩ := bp_list w sum rat
  obtain ⟨x,y,visit,rx,ry,pt,from',first,second⟩ := scale d hd nd
  obtain ⟨t,read,all⟩ := bp_read w kc lc hi hp pn two en rx
  have good := (all t read).2
  have sq := (bp_obstruction w kc lc hi hp pn two en curve nn qj from').2.2 t read
  refine ⟨x,y,t,visit,rx,ry,pt,from',read,good.1,good.2,sq,?_⟩
  intro u hu
  obtain ⟨v,du,hv⟩ := clear u hu
  exact ⟨fun xu => first v (am_move w du am_refl (am_rev xu) am_refl) hv,
    fun tu => second t v read (am_move w du am_refl (am_rev tu) am_refl) hv⟩

#print axioms bp_list
#print axioms BPInfinite
#print axioms bp_infinite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

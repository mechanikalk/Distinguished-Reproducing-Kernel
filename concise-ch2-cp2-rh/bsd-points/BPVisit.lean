import BPTraceOdd
import BPObstruction
import CountPrimes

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


variable {g h A B G H R S T U V W : X}

/-- Start at the unit point. Close under contact with the same line
    through the current point and the residual point. Neither rationality,
    trace, denominator nor any unboundedness condition occurs here. -/
def BPVisit (Q : X → X → Prop) (e o n q c x y : X) : Prop :=
  ∀ F : X → X → Prop, F e q →
    (∀ x y m d l u z v, F x y → BPContact Q e o m x y →
      BPLineAt Q e o n m d x y → BPLineAt Q e o n m d z v →
      FibrePoint Q e o c z v → IntrinsicSum Q x x l → IntrinsicSum Q l z u →
      am_mul Q e o m m u → F z v) → F x y

/-- The same visit defeats a proposed scale on both readings. -/
def BPOutside (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i p n q c H : X) : Prop :=
  ∃ x y, BPVisit Q e o n q c x y ∧ ZRational Q e o x ∧ ZRational Q e o y ∧
    FibrePoint Q e o c x y ∧ BPFromContact Q e o c x ∧
    (∀ u, am_mul Q e o H x u → ¬ Whole Q e o u) ∧
    ∀ t u, BPTrace Q e o K L i p x t → am_mul Q e o H t u → ¬ Whole Q e o u

theorem bp_smaller_scale (w : rw_marked Q e o f M D P)
    (hs : Whole Q e o s) (Hs : am_mul Q e o H s t)
    (miss : BPOutside Q e o K L i p n q c t) :
    BPOutside Q e o K L i p n q c H := by
  obtain ⟨x,y,visit,rx,ry,pt,from',first,second⟩ := miss
  have lift {x u} (xu : am_mul Q e o H x u) (hu : Whole Q e o u) :
      ∃ v, am_mul Q e o t x v ∧ Whole Q e o v := by
    obtain ⟨v,su,_⟩ := am_total w (am_star_axis w (whole_real w hs)) u
    exact ⟨v,am_compose w (aq_comm w Hs (ad_axis w su)) xu su,whole_mul w hs hu su⟩
  refine ⟨x,y,visit,rx,ry,pt,from',?_,?_⟩
  · intro u xu hu
    obtain ⟨v,tv,hv⟩ := lift xu hu
    exact first v tv hv
  intro z u read zu hu
  obtain ⟨v,tv,hv⟩ := lift zu hu
  exact second z v read tv hv

/-- Each contact extends an odd reading at a nonzero scale. The raw
    incidence is recorded separately from the arithmetic it entails. -/
theorem bp_extend (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (prime : CountPrime Q e o n) (nn : am_mul Q e o n n j) (hc : Whole Q e o c)
    (visit : BPVisit Q e o n q c x y) (rx : ZRational Q e o x) (ry : ZRational Q e o y)
    (pt : FibrePoint Q e o c x y) (bx : am_mul Q e o b x a) (ha : Whole Q e o a)
    (hb : Whole Q e o b) (oa : ¬ BPEven Q e o n a) :
    ∃ z v g B A, BPVisit Q e o n q c z v ∧ ZRational Q e o z ∧ ZRational Q e o v ∧
      FibrePoint Q e o c z v ∧ BPFromContact Q e o c z ∧ BPEven Q e o n g ∧
      am_mul Q e o b g B ∧ Whole Q e o B ∧ ¬ SameRow Q B o ∧
      am_mul Q e o B z A ∧ Whole Q e o A ∧ ¬ BPEven Q e o n A := by
  obtain ⟨r,xr⟩ := (an_group w).reversible.toProbeSum.total x n
  have ny := fun yo => bp_away w prime hb bx oa xr ((bp_blank w curve rx pt xr).mp yo)
  obtain ⟨m,d,z,_,_,rz,left,hit,third,_⟩ :=
    (bp_double w kc lc hi hp pn two en curve rx ry pt).2.mpr ny
  obtain ⟨l,u,xx,lz,mm⟩ := third.1
  obtain ⟨v,rv,right,onZ⟩ := third.2.2.1
  obtain ⟨g,B,A,eg,bg,hB,nb,Bz,hA,odd⟩ :=
    bp_grow w two prime en nn hc pt hit bx ha hb oa xx lz mm
  exact ⟨z,v,g,B,A,fun F start step => step x y m d l u z v (visit F start step)
    hit left right onZ xx lz mm,rz,rv,onZ,bp_from rx ry pt hit third,eg,bg,hB,nb,Bz,hA,odd⟩

#print axioms BPVisit
#print axioms BPOutside
#print axioms bp_smaller_scale
#print axioms bp_extend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

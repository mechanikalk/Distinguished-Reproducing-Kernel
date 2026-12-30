import OPDecaLimit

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

variable {T A : X → X → Prop} {H L G B W : X}

/-- Equal products HL and GB allow different label ranges.
    One first label has H distinct marks. Each of them has a
    second label shared by G distinct marks. -/
theorem op_chorus_fan (w : rw_marked Q e o f M D P)
    (hH : rc_count Q e o H) (hL : rc_count Q e o L)
    (hG : rc_count Q e o G) (hB : rc_count Q e o B) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (HL : am_mul Q e o H L h) (GB : am_mul Q e o G B h)
    (dbl : IntrinsicSum Q h h j) (pow : rpow_at Q e o d j W)
    (resp : ∀ p q q', T p q → SameRow Q q q' → T p q')
    (lab : ∀ p a a', A p a → SameRow Q a a' → A p a')
    (choose : ∀ u, rc_count Q e o u → (¬ SameRow Q u o) → Within Q e o u W →
      ∃ p q a, T p q ∧ A p a ∧ CountPrime Q e o p ∧ Within Q e o p d ∧
        OPResidueBand Q e o L q ∧ OPResidueBand Q e o B a ∧ ¬ CountDvd Q e o p u) :
    ∃ q S v, OPResidueBand Q e o L q ∧ OPRowProduct Q e o S H v ∧
      ∀ p, S p → T p q ∧ ∃ a R y, OPResidueBand Q e o B a ∧ A p a ∧
        OPRowProduct Q e o R G y ∧ ∀ r, R r → A r a := by
  obtain ⟨n,jn⟩ := (an_group w).reversible.toProbeSum.total j e
  have many := op_crowd_many (A := fun p =>
    (∃ q, OPResidueBand Q e o L q ∧ T p q) ∧ (∃ a, OPResidueBand Q e o B a ∧ A p a))
    w (count_add w hh hh dbl) hd nd pow jn
  obtain ⟨U,z,prod,marks⟩ := many (fun u hu nu lim => by
    obtain ⟨p,q,a,hit,second,hp,pd,band,range,miss⟩ := choose u hu nu lim
    exact ⟨p,⟨⟨q,band,hit⟩,⟨a,range,second⟩⟩,hp,pd,miss⟩)
  let good : X → Prop := fun p => ∃ a R y, OPResidueBand Q e o B a ∧ A p a ∧
    OPRowProduct Q e o R G y ∧ ∀ r, R r → A r a
  obtain ⟨V,k,x,rest,hk,kept⟩ := op_crowd_fan_prune (B := good) w hG hB hh GB dbl prod
    ⟨e,count_one w,am_one_live w,jn⟩ lab
    (fun a R y band part all p hit => ⟨a,R,y,band,hit,part,all⟩)
    (fun p up => (marks p up).1.2)
  obtain ⟨q,S,v,band,part,sub⟩ := op_crowd_band w hH hL HL rest hk resp
    (fun p vp => (marks p (kept p vp).1).1.1)
  exact ⟨q,S,v,band,part,fun p sp => ⟨(sub p sp).2,(kept p (sub p sp).1).2⟩⟩

#print axioms op_chorus_fan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

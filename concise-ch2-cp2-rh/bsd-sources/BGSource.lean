import BJRule
import BCNecessary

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


variable {g h A B C D' E F G H J R S T U V W Y Z : X}

/-- Retain the actual source of a rational tangent residual. The
    ordinate, slope and line of any proposed partner remain free. -/
def BGSource (Q : X → X → Prop) (e o c x U z : X) : Prop :=
  BJPoint Q e o c x U ∧ ∃ h l v, BPContact Q e o h x U ∧
    IntrinsicSum Q x x l ∧ IntrinsicSum Q l z v ∧ am_mul Q e o h h v

theorem bg_source :
    BPFromContact Q e o c z ↔ ∃ x U, BGSource Q e o c x U z := by
  constructor
  · rintro ⟨x,U,h,l,v,rx,rU,pt,hit,xx,lz,hh⟩
    exact ⟨x,U,⟨rx,rU,pt⟩,h,l,v,hit,xx,lz,hh⟩
  rintro ⟨x,U,⟨rx,rU,pt⟩,h,l,v,hit,xx,lz,hh⟩
  exact ⟨x,U,h,l,v,rx,rU,pt,hit,xx,lz,hh⟩

theorem bg_third (src : BGSource Q e o c x U z) : BJThird Q e o n x U x U z := by
  obtain ⟨_,h,l,v,hit,xx,lz,hh⟩ := src
  exact ⟨h,l,v,xx,lz,hh,.inr ⟨am_refl,hit⟩⟩

theorem bg_move (w : rw_marked Q e o f M D P)
    (src : BGSource Q e o c x U z) (eq : SameRow Q z y) : BGSource Q e o c x U y := by
  obtain ⟨pt,h,l,v,hit,xx,lz,hh⟩ := src
  exact ⟨pt,h,l,v,hit,xx,(ag_rows w am_refl eq am_refl).mp lz,hh⟩

theorem bg_live (w : rw_marked Q e o f M D P) (smooth : ¬ FibreSingular Q e o c)
    (src : BGSource Q e o c x U z) : ¬ SameRow Q U o := by
  obtain ⟨pt,_,_,_,hit,_⟩ := src
  exact bp_contact_live w smooth pt.2.2 hit

theorem bg_tangent (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (pt : BJPoint Q e o c x U) (live : ¬ SameRow Q U o) :
    ∃ z, BGSource Q e o c x U z := by
  obtain ⟨h,_,z,_,_,_,_,hit,third,_⟩ :=
    (bp_double w kc lc hi hp pn two en curve pt.1 pt.2.1 pt.2.2).2.mpr live
  obtain ⟨l,v,xx,lz,hh⟩ := third.1
  exact ⟨z,pt,h,l,v,hit,xx,lz,hh⟩

#print axioms BGSource
#print axioms bg_source
#print axioms bg_third
#print axioms bg_move
#print axioms bg_live
#print axioms bg_tangent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import BRReturn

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
variable {J₀ : X → Prop}

/-- Allow the answer to change by one specified factor. -/
def BNLift (Q : X → X → Prop) (e o : X) (J : X → Prop) (g x : X) : Prop :=
  J x ∨ ∃ t, am_mul Q e o g x t ∧ J t

/-- Multiplication by any accepted live rational is reversible
    for the test. Every rational square passes. -/
def BNLaw (Q : X → X → Prop) (e o : X) (J : X → Prop) : Prop :=
  (∀ x, BPSquare Q e o x → J x) ∧
  ∀ x y z, ZRational Q e o x → ¬ SameRow Q x o → J x →
    am_mul Q e o x y z → (J y ↔ J z)

theorem bn_square (w : rw_marked Q e o f M D P) :
    BNLaw Q e o (BPSquare Q e o) := by
  refine ⟨fun _ h => h,?_⟩
  rintro x y z _ nx ⟨r,hr,rr⟩ xy
  constructor
  · rintro ⟨s,hs,ss⟩
    obtain ⟨t,rs,_⟩ := am_total w (zr_axis w hr) s
    exact ⟨t,zr_mul w hr hs rs,rr_square_product w rr ss rs xy⟩
  rintro ⟨t,ht,tt⟩
  exact bp_square_distance w hr ht (fun ro => nx ((am_zero w rr).mpr (.inl ro))) rr xy tt

theorem bn_same (w : rw_marked Q e o f M D P) (law : BNLaw Q e o J₀)
    (eq : SameRow Q x y) : J₀ x ↔ J₀ y := by
  have re := zr_whole w (.inl (count_one w))
  exact law.2 e x y re (am_one_live w) (law.1 e ⟨e,re,am_one_left⟩)
    (am_move w am_one_left am_refl am_refl eq)

theorem bn_lift (w : rw_marked Q e o f M D P) (law : BNLaw Q e o J₀)
    (hg : ZRational Q e o g) (ng : ¬ SameRow Q g o) :
    BNLaw Q e o (BNLift Q e o J₀ g) := by
  refine ⟨fun _ h => .inl (law.1 _ h),?_⟩
  intro x y z hx nx accepted xy
  have ag := zr_axis w hg
  obtain ⟨u,gx,_⟩ := am_total w ag x
  obtain ⟨v,gy,_⟩ := am_total w ag y
  obtain ⟨t,gz,_⟩ := am_total w ag z
  have pick : ∀ a b, am_mul Q e o g a b → (BNLift Q e o J₀ g a ↔ J₀ a ∨ J₀ b) := by
    intro a b gb
    constructor
    · rintro (yes|⟨h,gh,yes⟩)
      · exact .inl yes
      exact .inr ((bn_same w law (am_congr w gh gb am_refl am_refl)).mp yes)
    rintro (yes|yes)
    · exact .inl yes
    exact .inr ⟨b,gb,yes⟩
  have uy := am_compose w gx xy gz
  have xv := bhc_assoc w (aq_comm w gx (zr_axis w hx)) gy uy
  have split := (pick _ _ gx).mp accepted
  refine (pick _ _ gy).trans (Iff.trans ?_ (pick _ _ gz).symm)
  rcases split with yes|yes
  · have a := law.2 _ _ _ hx nx yes xy
    have b := law.2 _ _ _ hx nx yes xv
    exact ⟨fun h => h.elim (fun j => .inl (a.mp j)) (fun j => .inr (b.mp j)),
      fun h => h.elim (fun j => .inl (a.mpr j)) (fun j => .inr (b.mpr j))⟩
  obtain ⟨s,gg,_⟩ := am_total w ag g
  obtain ⟨l,sz,_⟩ := am_total w (am_closed w gg ag) z
  have hu := zr_mul w hg hx gx
  have nu := aq_live w gx ng nx
  have a := law.2 _ _ _ hu nu yes uy
  have b := law.2 _ _ _ hu nu yes (aq_quad w gg xy gx gy sz)
  have c := law.2 _ _ _ (zr_mul w hg hg gg) (aq_live w gg ng ng) (law.1 _ ⟨g,hg,gg⟩) sz
  have d := b.trans c.symm
  exact ⟨fun h => h.elim (fun j => .inr (a.mp j)) (fun j => .inl (d.mp j)),
    fun h => h.elim (fun j => .inr (d.mpr j)) (fun j => .inl (a.mpr j))⟩

#print axioms BNLift
#print axioms BNLaw
#print axioms bn_square
#print axioms bn_same
#print axioms bn_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

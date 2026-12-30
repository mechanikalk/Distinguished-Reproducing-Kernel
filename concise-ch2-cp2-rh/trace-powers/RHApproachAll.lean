import RHApproachCount

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- The precision theorem gives the full tolerance quantifier as
    soon as counts dominate positive inverses. The concrete proof
    below supplies that fact for the ordered model. -/
theorem approach_every (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (cover : ∀ a, ro_positive Q e o a →
      ∃ j b y, rc_count Q e o j ∧ am_mul Q e o j a b ∧
        ro_real_square Q e o y ∧ IntrinsicSum Q e y b)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n) (band : PrimeBand Q e o n s) :
    TraceApproach Q e o S K L s ∧ TraceDecay Q e o S K L s := by
  obtain ⟨t,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  have near : TraceApproach Q e o S K L s := by
    intro a pa
    obtain ⟨j,b,y,cj,ja,py,ey⟩ := cover a pa
    obtain ⟨_,_,_,_,_,all⟩ := powers_counts w hi eq k' l' ee cj
    obtain ⟨r,c,z,q,h,H,m,_,_,_,cs,shift,_,path,dist,hh,HH,_,_,lt⟩ := all p n s hp pn band
    exact ⟨r,c,z,q,h,H,m,cs,shift,path,dist,hh,HH,lt a b y ja py ey⟩
  obtain ⟨_,_,_,_,_,_,⟨_,_,_,_,_,pr,_⟩,_⟩ := band
  exact ⟨near,gap_approach w hi eq k' l' (ad_axis w pr) near⟩

open Concise.ClaudeModel Concise.ClaudeModel.Fld
open Concise.FieldModel
open Concise.FieldModel.Euclid (Complex Line)
open Concise.FieldModel.Ordered (series)

variable {g' : Pt Complex} {M' D' P' N' : Pt Complex → Pt Complex → Prop}
variable {x' y' z' : Pt Complex}

local notation "R₀" => ContactLevel (Concise.ClaudeModel.Q (F := Complex))
local notation "E₀" => (pe : Pt Complex)
local notation "O₀" => (po : Pt Complex)

/-- The normalized presentation retains the actual blank point. -/
theorem approach_origin (w : rw_marked Concise.ClaudeModel.Q E₀ O₀ g' M' D' P')
    (blank : Origin R₀ x') : x' = po := by
  apply origin_iff'.mp
  intro y hit
  rcases (bare_level w).2 with d|d
  · exact blank y ((d _ _).mp hit)
  obtain ⟨z,_,zy⟩ := (an_group w).inverse y
  exact blank z ((d _ _).mp ⟨y,zy,hit⟩)

/-- The existence proof discharges the count bound at every name
    of the origin. The concrete field is used only on this branch. -/
theorem approach_witness :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      Q e e ∧ rax_solution Q e K L ∧ ∀ o, Origin Q o →
      ∀ a, ro_positive Q e o a → ∃ j b y, rc_count Q e o j ∧ am_mul Q e o j a b ∧
        ro_real_square Q e o y ∧ IntrinsicSum Q e y b := by
  obtain ⟨R,N,base⟩ := hs_model_base Complex
  obtain ⟨K,L,sol⟩ := hs_frame_support.mp ⟨po,pf,R,N,base,hs_constructed_closure⟩
  obtain ⟨o,f,M,D,P,w⟩ := (hs_literal_solution.mp sol).1
  have zo := origin_iff'.mp (ra_origin w)
  subst o
  obtain ⟨loop,again⟩ := axisread_level sol
  obtain ⟨⟨_,v⟩,_⟩ := bare_transfer w (bare_level w).2
  refine ⟨Pt Complex,R₀,E₀,K,L,loop,again,?_⟩
  intro x blank
  have same := approach_origin w blank
  subst x
  exact fun _ => approach_cofinal w v

#print axioms approach_every
#print axioms approach_origin
#print axioms approach_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

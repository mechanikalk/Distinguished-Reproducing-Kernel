import ReturnExposureSigned


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}
variable {s n g : X}

theorem rf_total (p : Spine Q e f o) (x y w : X) : ∃ u, Deflect Q e x y w u := by
  obtain ⟨_,ra,h,_⟩ := pair_value p w y
  obtain ⟨v,s⟩ := scale_full p ra x
  obtain ⟨_,a⟩ := sum_full p w v
  exact ⟨_,(deflect_iff p).mpr ⟨_,_,h,s,a⟩⟩

theorem rf_neutral (p : Spine Q e f o) (r : Origin Q x) (h : Deflect Q e x y w u) :
    SameRow Q w u := by
  obtain rfl := p.pin r
  obtain ⟨_,v,_,sc,s⟩ := (deflect_iff p).mp h
  have z := padded_scale p sc
  subst v
  exact (sum_laws p).single ((sum_laws p).reversible.zero p.origin w).2 s

theorem rf_parallel (p : Spine Q e f o) (nk : ¬ Origin Q k) (same : Same Q k x t)
    (h : Deflect Q e x y w u) (j : Deflect Q e t y w v) : Same Q k u v := by
  obtain ⟨_,_,a,sx,ax⟩ := (deflect_iff p).mp h
  obtain ⟨_,_,b,st,at'⟩ := (deflect_iff p).mp j
  obtain rfl := pair_unique p a b
  obtain ⟨_,d,de⟩ := p.moves.dilations _ sx.1
  obtain ⟨_,dx,rx⟩ := (ev_scale_iff p d de).mpr sx
  obtain ⟨_,dt,rt⟩ := (ev_scale_iff p d de).mpr st
  refine (sum_laws p).reversible.compatible nk (fun _ _ => Iff.rfl) ?_ ax at'
  exact fun i ri => (rx i).symm.trans ((d.compatible nk same dx dt i ri).trans (rt i))

theorem rf_collapse (p : Spine Q e f o) (anc : Anchor Q e) (hit : Q w y)
    (h : Deflect Q e w y w u) : Origin Q u := by
  obtain ⟨_,_,a,sc,s⟩ := (deflect_iff p).mp h
  obtain ⟨_,z,neg⟩ := (anchor_edge p.incidence p.moves anc a.1).mp ((pair_hit p a).mp hit)
  have m := add_scaled p sc s ((p.incidence.projective_plus p.moves _ _ _).mpr neg)
  exact (pj_zero p z m).symm ▸ p.origin

theorem rf_adjoint (p : Spine Q e f o) (h : Deflect Q e x y w u)
    (j : Deflect Q e y x k v) : Q u k ↔ Q w v := by
  obtain ⟨_,_,pair,_⟩ := pair_value p u k
  exact (pair_hit p pair).trans (pair_hit p (deflection_pair p h j pair)).symm

#print axioms rf_total
#print axioms rf_neutral
#print axioms rf_parallel
#print axioms rf_collapse
#print axioms rf_adjoint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

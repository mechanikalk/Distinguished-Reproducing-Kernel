import HTLift

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {φ ψ ρ σ : α → X}

variable {A B C E G J N P' S : X × (α → X)}
variable {U V W Y Z : (X × (α → X)) × (X × (α → X))}

/-- A graph sum reaching a blank row can use the actual origin. -/
theorem ht_origin (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    {p : α → X → Prop} (h : F p a) (zero : SameRow Q a o) : F p o := by
  refine idx (fun _ G => ∀ t, G p t → SameRow Q t o → G p o)
    (fun _ _ _ => rfl) ?_ a h zero
  rintro _ _ _ _ _ _ ⟨x,y,hx,hy,xy⟩ blank
  exact ⟨x,y,hx,hy,(ag_rows w am_refl am_refl blank).mp xy⟩

/-- Take any second slot. The eigen-equation against a response-only
    test identifies its pairing without prescribing its normalization. -/
theorem ht_recover (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (idx : IndexSum Q o I F)
    (dd : am_mul Q e o d d z) (hh : am_mul Q e o h h a) (az : IntrinsicSum Q a z o)
    (mem : R φ ρ) (live : ∃ j, I j ∧ ¬ SameRow Q (φ j) o)
    (ev : HTEigen Q e o F R h ((e,φ),B) ((h,φ),(e,ρ))) :
    HPMode Q e o K L d I F R φ ρ := by
  refine ⟨mem,live,?_⟩
  intro ψ σ selected
  have rz := am_closed w dd (ad_axis w dd)
  obtain ⟨u,terms⟩ := index_total
    (u':=fun j => GraphPair Q e o K L d (ρ j) (φ j) (σ j) (ψ j)) w idx (by
      intro j _
      obtain ⟨v,rs,_⟩ := ap_total w (ρ j) (σ j)
      obtain ⟨m,xy,_⟩ := ap_total w (φ j) (ψ j)
      obtain ⟨b,zm,_⟩ := am_total w rz m
      obtain ⟨s,vb⟩ := (an_group w).reversible.toProbeSum.total v b
      exact ⟨s,(graph_pair_iff w k' l' dd rs xy zm).mpr vb⟩)
  obtain ⟨v,m,t,rs,xy,zm,vt⟩ := hp_mixed (ρ:=ρ) (φ:=φ) (σ:=σ) (ψ:=ψ)
    w k' l' dd idx terms
  obtain ⟨p,hm,_⟩ := am_total w (ad_axis w hh) m
  have back := ev.1.2
  obtain ⟨q,bq⟩ := ht_read_total (A:=B) (B:=(e,σ)) w idx back.1 am_unit
  have pq := back.2.2 ψ σ selected p q (ht_unit_read (φ:=φ) (ψ:=ψ) xy w hm) bq
  have uv := ht_symmetric w idx ev.1
  have pad := ht_pad (A:=(o,φ)) w idx uv.1 am_refl (am_null w)
  have put := ht_pad (A:=(o,φ)) w idx uv.2.1 am_refl (am_null w)
  have hv := ev.2.2 ((o,φ),(e,σ)) ⟨am_null w,am_unit⟩ q v
    (pad.2 _ q bq) (put.2 _ v (ht_unit_read (φ:=ρ) (ψ:=σ) rs w am_one_left))
  have av := am_compose w hh hm (am_move w hv am_refl (am_rev pq) am_refl)
  exact ht_origin w idx terms ((an_group w).single vt (ad_right w (an_group w) az av zm am_zero_left))

#print axioms ht_origin
#print axioms ht_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

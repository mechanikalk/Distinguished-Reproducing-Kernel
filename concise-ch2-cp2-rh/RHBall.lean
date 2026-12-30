import RHNorm

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {K L : X → X → X → Prop}
variable {e o f x y u v a b : X}

/-- On the open ball the two faces recover the pairing from a single
    comparison. The exceptional product three would have norm below one. -/
theorem ball_match (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hx : rball Q e o x) (hy : rball Q e o y)
    (hu : rball Q e o u) (hv : rball Q e o v)
    (xy : ap_value Q e o x y a) (uv : ap_value Q e o u v b)
    (hit : hs_match K L x y u v) : SameRow Q a b := by
  have g := (an_group w).reversible.toProbeSum
  obtain ⟨t,two⟩ := g.total e e
  obtain ⟨n,three⟩ := g.total t e
  rcases hs_match_ambiguity w two three xy uv (hs_match_tables k' l' hit) with h|⟨_,ab⟩
  · exact h
  obtain ⟨c,_,ac,_⟩ := am_star_total w xy.1
  obtain ⟨d,_,bd,_⟩ := am_star_total w uv.1
  obtain ⟨r,ar,_⟩ := am_total w xy.1 c
  obtain ⟨s,bs,_⟩ := am_total w uv.1 d
  have hr := rball_cross w hx hy xy (ap_swap w xy ac) ar
  have hs := rball_cross w hu hv uv (ap_swap w uv bd) bs
  have ht := rc_succ (count_one w) two
  have hn := rc_succ ht three
  have sn := rc_self w hn
  obtain ⟨p,nn,_⟩ := am_total w (am_star_axis w sn) n
  have np : NormAt Q e o n p := ⟨n,sn,nn⟩
  have rs := norm_mul w ⟨c,ac,ar⟩ ⟨d,bd,bs⟩ ab np
  have lt := rball_factor w (rr_norm w ac ar) (.inl hr) hs rs
  have hp := count_mul w hn hn nn
  obtain ⟨q,hq,nq,pq⟩ := (roc_gap w hp (count_one w)).mp lt
  have po := ((count_partition w hp hq pq).resolve_right (fun h => nq h.2)).1
  exact (roc_live w ht three ((norm_zero w np).mp po)).elim

#print axioms ball_match
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

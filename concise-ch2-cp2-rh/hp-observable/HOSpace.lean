import HOColumns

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

variable {φ ψ ρ σ : (X → X → X) → X}
variable {A B C E G J N P' S : X × ((X → X → X) → X)}
variable {U V W Y Z : (X × ((X → X → X) → X)) × (X × ((X → X → X) → X))}
variable {l x' y' z' p' q' u' v' a' b' c' d' : X}

/-- Agreement with an actual table transfers all its zero readings. -/
theorem ho_copy (w : rw_marked Q e o f M D P) {T : ((X → X → X) → X) → Prop}
    (mem : T φ) (ra : Aligned Q e A.1)
    (same : ∀ C : X × ((X → X → X) → X), Aligned Q e C.1 →
      HTAgree Q e o (HOSum Q o) A C (e,φ) C) :
    HOSeen Q e o (HOSum Q o) T A := by
  refine ⟨ra,?_⟩
  intro C rc miss t ca
  obtain ⟨b,cx⟩ := ht_read_total (A:=C) (B:=(e,φ)) w (ho_idx w) rc am_unit
  have eq := ht_flip w (ho_idx w) ra rc am_unit rc (same C rc) b t cx ca
  exact am_trans (am_rev eq) (miss φ mem b cx)

/-- Testing against the missed first direction detects exactly the left boundary. -/
theorem ho_input (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) :
    HOSeen Q e o (HOSum Q o) (fun φ => ∃ ρ, HOEdge Q e o K L p φ ρ) A ↔ ∃ x, HOAt Q e o A o x := by
  constructor
  · intro seen
    obtain ⟨x,y,atA⟩ := ho_at (A:=A) w seen.1
    obtain ⟨b,read⟩ := ht_read_total (A:=HORow e x o) (B:=A) w (ho_idx w) am_unit seen.1
    have blank := seen.2 (HORow e x o) am_unit (by
      rintro φ ⟨ρ,mem⟩ t ht
      obtain ⟨_,atφ,_⟩ := ho_member w k' l' pr mem
      exact ho_low w atφ ht) b read
    obtain ⟨a,xx,_⟩ := ap_total w x x
    have ba := ho_eval w ho_row atA xx (ap_zero w y)
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) a).2 read
    exact ⟨y,ho_move w atA ((ah_anisotropic w xx).mp (am_trans (am_rev ba) blank)) am_refl⟩
  rintro ⟨x,atA⟩
  obtain ⟨φ,ρ,mem,atφ,_⟩ := ho_realize w k' l' pr x
  exact ho_copy (φ:=φ) w ⟨ρ,mem⟩ (ad_axis w atA.1) (fun _ => ho_ext w atA atφ)

/-- Test (pt,t) at the actual discrepancy t. Its squared length
    vanishes, so every surviving response is an original column. -/
theorem ho_response (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) :
    HOSeen Q e o (HOSum Q o) (fun ρ => ∃ φ, HOEdge Q e o K L p φ ρ) B ↔ ∃ y, HORsp Q e o r B y := by
  constructor
  · intro seen
    obtain ⟨x,y,atB⟩ := ho_at (A:=B) w seen.1
    obtain ⟨v,rx,_⟩ := am_total w (am_star_axis w (am_star_rev w pr)) x
    obtain ⟨t,vy⟩ := (an_group w).reversible.toProbeSum.total v y
    obtain ⟨u,pt,_⟩ := am_total w (am_star_axis w pr) t
    obtain ⟨b,read⟩ := ht_read_total (A:=HORow e u t) (B:=B) w (ho_idx w) am_unit seen.1
    have blank := seen.2 (HORow e u t) am_unit (by
      rintro ρ ⟨φ,mem⟩ a ht
      obtain ⟨_,_,atρ⟩ := ho_member w k' l' pr mem
      exact ho_blind w pr pt atρ ht) b read
    have to' := (ah_anisotropic w (ho_probe w pr pt atB rx vy read)).mp blank
    exact ⟨x,v,y,atB,rx,(ag_rows w am_refl am_refl to').mp vy⟩
  rintro ⟨x,rsp⟩
  obtain ⟨φ,ρ,mem,_,atρ⟩ := ho_realize w k' l' pr x
  have same := fun (C : X × ((X → X → X) → X)) (rc : Aligned Q e C.1) =>
    ho_same_rsp w rsp atρ rc
  obtain ⟨_,_,atB,_⟩ := rsp
  exact ho_copy (φ:=ρ) w ⟨φ,mem⟩ (ad_axis w atB.1) same

theorem ho_space (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) :
    HOSpace Q e o (HOSum Q o) (HOEdge Q e o K L p) U ↔ ∃ x y, HORep Q e o r U x y := by
  constructor
  · rintro ⟨one,two⟩
    obtain ⟨x,hx⟩ := (ho_input w k' l' pr).mp one
    obtain ⟨y,hy⟩ := (ho_response w k' l' pr).mp two
    exact ⟨x,y,hx,hy⟩
  rintro ⟨x,y,hx,hy⟩
  exact ⟨(ho_input w k' l' pr).mpr ⟨x,hx⟩,(ho_response w k' l' pr).mpr ⟨y,hy⟩⟩

#print axioms ho_copy
#print axioms ho_input
#print axioms ho_response
#print axioms ho_space
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

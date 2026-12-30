import RHBarePower

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- The choice between the two cases is decided constructively.
    Every available unit works for the normalized relation. -/
theorem bare_level (w : rw_marked Q e o f M D P) :
    ContactLevel Q e e ∧
    (Equivalent Q (ContactLevel Q) ∨ Equivalent (po_flip Q o) (ContactLevel Q)) := by
  rcases rt_decide w with loop|off
  · have self : ∃ i, Q i i := ⟨e,loop⟩
    exact ⟨.inl ⟨self,loop⟩,.inl (fun _ _ =>
      ⟨fun h => .inl ⟨self,h⟩,fun h => (h.resolve_right (fun a => a.1 self)).2⟩)⟩
  have no : ¬ ∃ i, Q i i := by
    rintro ⟨i,ii⟩
    exact off ((ap_contact ((un_level w).mpr (.inl ii))).mp ii)
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  have ne := (an_contact w en).resolve_left off
  refine ⟨.inr ⟨no,o,n,ra_origin w,en,w.1 _ _ ne⟩,.inr ?_⟩
  intro x y
  constructor
  · rintro ⟨t,yt,xt⟩
    exact .inr ⟨no,o,t,ra_origin w,yt,xt⟩
  intro h
  obtain ⟨_,_,t,blank,yt,xt⟩ := h.resolve_left (fun q => no q.1)
  exact ⟨t,(ag_rows w am_refl am_refl ((am_is_zero w).mp blank)).mp yt,xt⟩

/-- Either presentation preserves all the arithmetic used below.
    The comparison, pairing and multiplication are transported
    without changing any point argument. -/
theorem bare_transfer (w : rw_marked Q e o f M D P)
    (side : Equivalent Q R ∨ Equivalent (po_flip Q o) R) :
    (∃ N, rw_marked R e o f N D P) ∧
    (∀ x y z, ap_value Q e o x y z → ap_value R e o x y z) ∧
    (∀ x y, ac_shift Q e o x y → ac_shift R e o x y) ∧
    (∀ x y z, am_mul Q e o x y z ↔ am_mul R e o x y z) := by
  rcases side with d|d
  · exact ⟨⟨_,au_marked d w⟩,fun _ _ _ => au_value d,fun _ _ => au_shift d,
      fun _ _ _ => ⟨au_mul d,au_mul d.reverse⟩⟩
  exact ⟨⟨_,au_marked d (hs_flip_marked w)⟩,
    fun _ _ _ v => au_value d (hs_flip_value w v),
    fun _ _ v => au_shift d (hs_flip_shift w v),
    fun _ _ _ => ⟨fun v => au_mul d (hs_flip_product w v),
      fun v => au_mul (an_flip w).2.1 (hs_flip_product (hs_flip_marked w) (au_mul d.reverse v))⟩⟩

/-- A second application of the level normalization returns it exactly. -/
theorem bare_stable (w : rw_marked Q e o f M D P) :
    Equivalent (ContactLevel (ContactLevel Q)) (ContactLevel Q) := by
  have hit : ∃ i, ContactLevel Q i i := ⟨e,(bare_level w).1⟩
  exact fun _ _ => ⟨fun h => (h.resolve_right (fun a => a.1 hit)).2,fun h => .inl ⟨hit,h⟩⟩

#print axioms bare_level
#print axioms bare_transfer
#print axioms bare_stable
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import HOEigen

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

/-- Observable eigenstates pass even the old ambient test. -/
theorem ho_full (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q) :
    HOEigen Q e o K L p h U V ↔ HOAction Q e o (HOSum Q o) (HOEdge Q e o K L p) U V ∧
      HTEigen Q e o (HOSum Q o) (HOEdge Q e o K L p) h U V := by
  constructor
  · intro ev
    obtain ⟨x,y,one⟩ := (ho_space w k' l' pr).mp ev.1.1
    obtain ⟨z,t,two⟩ := (ho_space w k' l' pr).mp ev.1.2.1
    have hh := ((ho_eigen w k' l' pr pn en one).mp ev).2.2.2
    obtain ⟨hx,hy⟩ := ho_scaled w k' l' pr pn en one two (ad_axis w hh) ev.2.2
    exact ⟨ev.1,ev.1.2.2,ev.2.1,fun _ valid _ _ => ho_scale w one two hx hy valid⟩
  rintro ⟨act,_,live,tests⟩
  exact ⟨act,live,fun W space => tests W (ho_valid space)⟩

theorem ho_roots (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q) :
    ∃ h g, IntrinsicSum Q h g o ∧ ¬ SameRow Q h g ∧
      am_star Q e o h h ∧ am_star Q e o g g ∧ am_mul Q e o h h q ∧ am_mul Q e o g g q ∧
      ∀ t, (∃ U V, HOEigen Q e o K L p t U V) ↔ SameRow Q t h ∨ SameRow Q t g := by
  obtain ⟨⟨h,real,hh⟩,live⟩ := ho_positive w pr pn en
  obtain ⟨g,hg,_⟩ := (an_group w).inverse h
  have rh := ad_axis w hh
  have rg := az_diff_axis w rh (am_null w) hg
  obtain ⟨a,ha,_⟩ := am_total w rh g
  obtain ⟨b,gb,_⟩ := am_total w rg g
  have qa := ag_distrib w hg hh ha (am_zero_right w rh)
  have ab := ad_right w (an_group w) hg ha gb am_zero_left
  have gg := am_move w gb am_refl am_refl (an_unique w ab (an_swap w qa))
  have sg := ro_difference w real am_star_zero hg
  refine ⟨h,g,hg,?_,real,sg,hh,gg,?_⟩
  · intro eq
    have ho := ri_half_unique w ((ag_rows w am_refl (am_rev eq) am_refl).mp hg)
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1 am_refl
    exact live ((am_zero w hh).mpr (.inl ho))
  intro t
  refine (ho_live w k' l' pr pn en).trans ⟨?_,?_⟩
  · intro tt
    exact (rr_square_split w hh tt).imp am_rev (fun ht => an_unique w ht hg)
  rintro (th|tg)
  · exact am_move w hh (am_rev th) (am_rev th) am_refl
  exact am_move w gg (am_rev tg) (am_rev tg) am_refl

/-- Return to the original member by using its actual response in
    the output slot. Use the observable operator in both directions. -/
theorem ho_graph (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q) (dd : am_mul Q e o d d z) :
    GraphNull Q e o K L d HOPlaces (HOSum Q o) (HOEdge Q e o K L p) ↔ IntrinsicSum Q q z o := by
  have idx := ho_idx w
  constructor
  · intro null
    obtain ⟨φ,ρ,mode⟩ := hp_mode_iff.mp null
    obtain ⟨i,hi⟩ := turn_exists w
    obtain ⟨_,h,_,a,_,_,_,_,_,_,_,_,_,hh,az,_⟩ := hp_adjoint w k' l' idx dd mode hi
    obtain ⟨k,ev⟩ := ht_lift w k' l' idx dd hh az mode
    have act := ho_retain w idx mode.1 ev
    have hq := (ho_live (h:=h) w k' l' pr pn en).mp
      ⟨_,_,(ho_full w k' l' pr pn en).mpr ⟨act,ev⟩⟩
    exact (ag_rows w (am_congr w hh hq am_refl am_refl) am_refl am_refl).mp az
  intro qz
  obtain ⟨⟨h,_,hh⟩,live⟩ := ho_positive w pr pn en
  have rh := ad_axis w hh
  obtain ⟨φ,ρ,mem,atφ,atρ⟩ := ho_realize w k' l' pr h
  obtain ⟨_,σ,_,_,atσ⟩ := ho_realize w k' l' pr e
  have one : HORep Q e o r ((e,φ),(e,σ)) h e := ⟨atφ,atσ⟩
  have two : HORep Q e o r ((h,φ),(e,ρ)) q h :=
    ⟨ho_scale_at w atφ (am_zero_right w rh) hh (am_one_right w rh),atρ⟩
  have act := ho_make w k' l' pr pn en one two
    (am_one_right w (am_star_axis w (ro_self w (ho_positive w pr pn en).1))) am_refl
  have ev := (ho_eigen w k' l' pr pn en one).mpr
    ⟨act,am_one_live w,am_one_right w rh,hh⟩
  refine hp_mode_iff.mpr ⟨φ,ρ,ht_recover w k' l' idx dd hh qz mem
    ⟨(fun _ b => b),.inr rfl,?_⟩ ((ho_full w k' l' pr pn en).mp ev).2⟩
  intro zero
  exact live ((am_zero w hh).mpr (.inl ((am_zero w atφ.2).mpr (.inr zero))))

#print axioms ho_full
#print axioms ho_roots
#print axioms ho_graph
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

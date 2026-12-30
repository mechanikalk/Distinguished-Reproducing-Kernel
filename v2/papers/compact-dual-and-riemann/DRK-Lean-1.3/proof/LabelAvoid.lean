import LabelFibre

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P : X → X → Prop} {e o f : X}

/-- A positive strict upper bound on all squared norms of a set of rows. -/
def LabelBounded (Q : X → X → Prop) (e o : X) (A : X → Prop) : Prop :=
  ∃ t, ro_positive Q e o t ∧ ∀ z, A z → ∀ n, ap_value Q e o z z n → ro_less Q e o n t

/-- The sum of two positive bounds works for the union, including overlapping sets. -/
theorem label_bound_union (w : rw_marked Q e o f M D P) {A B : X → Prop}
    (ha : LabelBounded Q e o A) (hb : LabelBounded Q e o B) :
    LabelBounded Q e o (fun z => A z ∨ B z) := by
  obtain ⟨a,pa,ba⟩ := ha
  obtain ⟨b,pb,bb⟩ := hb
  obtain ⟨t,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  refine ⟨t,ro_rise w pa.1 pb ab,?_⟩
  rintro z (inA|inB) n zz
  · exact ro_trans w (ba z inA n zz) ⟨b,pb,ab⟩
  exact ro_trans w (bb z inB n zz) ⟨a,pa,an_swap w ab⟩

/-- A family indexed by six covering rows is bounded whenever each fibre is.
The inclusion test transports the index to any other name of its row. -/
theorem label_bound_cover (w : rw_marked Q e o f M D P)
    {W A : X → Prop} {a b c i j k : X}
    (aa : Aligned Q e a) (ab : Aligned Q e b) (ac : Aligned Q e c)
    (ai : Aligned Q e i) (aj : Aligned Q e j) (ak : Aligned Q e k)
    (cover : ∀ z, W z → SameRow Q z a ∨ SameRow Q z b ∨ SameRow Q z c ∨
      SameRow Q z i ∨ SameRow Q z j ∨ SameRow Q z k)
    (F : X → X → Prop)
    (each : ∀ u, Aligned Q e u → LabelBounded Q e o (F u))
    (hit : ∀ z, A z → ∃ u, W u ∧ ∀ y, SameRow Q u y → F y z) :
    LabelBounded Q e o A := by
  obtain ⟨t,pt,bd⟩ := label_bound_union w (each a aa)
    (label_bound_union w (each b ab) (label_bound_union w (each c ac)
      (label_bound_union w (each i ai) (label_bound_union w (each j aj) (each k ak)))))
  refine ⟨t,pt,?_⟩
  intro z hz n zz
  refine bd z ?_ n zz
  obtain ⟨u,wu,move⟩ := hit z hz
  rcases cover u wu with h|h|h|h|h|h
  · exact .inl (move a h)
  · exact .inr (.inl (move b h))
  · exact .inr (.inr (.inl (move c h)))
  · exact .inr (.inr (.inr (.inl (move i h))))
  · exact .inr (.inr (.inr (.inr (.inl (move j h)))))
  exact .inr (.inr (.inr (.inr (.inr (move k h)))))

/-- Simultaneously avoid W/W and d(W/W) in the recovered scalar arithmetic.
Cover entries may repeat and need not themselves belong to W. -/
theorem label_avoid (w : rw_marked Q e o f M D P)
    {W : X → Prop} {d a b c i j k : X}
    (rd : Aligned Q e d)
    (aa : Aligned Q e a) (ab : Aligned Q e b) (ac : Aligned Q e c)
    (ai : Aligned Q e i) (aj : Aligned Q e j) (ak : Aligned Q e k)
    (cover : ∀ z, W z → SameRow Q z a ∨ SameRow Q z b ∨ SameRow Q z c ∨
      SameRow Q z i ∨ SameRow Q z j ∨ SameRow Q z k)
    (nz : ∀ z, W z → ¬ SameRow Q z o) :
    ∃ r, Aligned Q e r ∧ ¬ SameRow Q r o ∧
      (¬ ∃ u v, W u ∧ W v ∧ am_mul Q e o r u v) ∧
      (¬ ∃ u v p, W u ∧ W v ∧ am_mul Q e o r u p ∧ am_mul Q e o d v p) := by
  let A (t z : X) := ∃ u v p, W u ∧ W v ∧ am_mul Q e o z u p ∧ am_mul Q e o t v p
  have bound : ∀ t, Aligned Q e t → LabelBounded Q e o (A t) := by
    intro t rt
    let B (u z : X) := (¬ SameRow Q u o) ∧
      ∃ v p, W v ∧ am_mul Q e o z u p ∧ am_mul Q e o t v p
    refine label_bound_cover w aa ab ac ai aj ak cover B ?_ ?_
    · intro u ru
      let C (v z : X) := (¬ SameRow Q u o) ∧
        ∃ p, am_mul Q e o z u p ∧ am_mul Q e o t v p
      refine label_bound_cover w aa ab ac ai aj ak cover C ?_ ?_
      · intro v rv
        obtain ⟨p,tv,_⟩ := am_total w rt v
        obtain ⟨s,div,_⟩ := hs_div_total w (am_closed w tv rv) ru
        obtain ⟨m,ss,_⟩ := ap_total w s s
        obtain ⟨h,me⟩ := (an_group w).reversible.toProbeSum.total m e
        refine ⟨h,ro_rise w (ro_diag w ss) (ro_unit w) me,?_⟩
        rintro z ⟨nu,q,zu,tv'⟩ n zz
        have zs := hs_div_unique w ((hs_div_exact w ru nu).mpr zu) div
          (am_congr w tv' tv am_refl am_refl) am_refl
        have mn := ap_unique w ss (ap_compat w zz zs zs am_refl)
        exact ro_lt_rows w (show ro_less Q e o m h from ⟨e,ro_unit w,me⟩) mn am_refl
      rintro z ⟨nu,v,p,wv,zu,tv⟩
      exact ⟨v,wv,fun _ vy => ⟨nu,p,zu,am_move w tv am_refl vy am_refl⟩⟩
    rintro z ⟨u,v,p,wu,wv,zu,tv⟩
    exact ⟨u,wu,fun _ uy => ⟨fun yo => nz u wu (am_trans uy yo),
      v,p,wv,am_move w zu am_refl uy am_refl,tv⟩⟩
  obtain ⟨h,⟨⟨r,star,rr⟩,nh⟩,bd⟩ := label_bound_union w (bound e am_unit) (bound d rd)
  have rh := norm_pair_axis w (p:=r) (n:=h) ⟨r,star,rr⟩
  have avoid : ¬ (A e r ∨ A d r) := fun hit => ro_strict w (bd r hit h rh) am_refl
  refine ⟨r,am_star_axis w star,fun zero => nh ((ah_anisotropic w rh).mpr zero),
    ?_,fun hit => avoid (.inr hit)⟩
  rintro ⟨u,v,wu,wv,ru⟩
  exact avoid (.inl ⟨u,v,v,wu,wv,ru,am_one_left⟩)

#print axioms label_avoid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

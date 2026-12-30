import ParticleTogetherDivide

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ : X → X → X → Prop}
variable {e o f r t : X}
variable {F' G' : X → X → Prop}
variable {u v : X}

/-- Vanishing on the first frame leaves a diagonal product of
    the two frame readings and one linear reading. Vanishing on
    a second frame with both coordinates live kills that last
    reading. No division is needed on the original axes. -/
theorem particle_together_four (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (test : Coupling Q e o t K Φ) (ee : Φ e e o) (ff : Φ f f o)
    (basis : PlaneFrame Q e o e u v)
    (fu : ¬ F' u o) (gu : ¬ G' u o) (fv : ¬ F' v o) (gv : ¬ G' v o)
    (uu : Φ u u o) (vv : Φ v v o) :
    ∀ x, Φ x x o := by
  obtain ⟨h,k,gh,fk⟩ := particle_together_divide w kc lp two three select first second test ee ff
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨s,hk⟩ := add h k
  have expand := particle_coupling_expand w kc lp two three select first second test
  have factor (x z : X) (hit : Φ x x z) :
      ∃ a b m l, F' x a ∧ G' x b ∧ am_mul Q e o a b m ∧
        ap_value Q e o x s l ∧ am_mul Q e o m l z := by
    obtain ⟨a,b,fa,gb,i,j,⟨p,xp,ai⟩,⟨q,xq,bj⟩,ij⟩ := (expand x x z).mp hit
    obtain ⟨m,ab,_⟩ := am_total w (ad_axis w ai) b
    obtain ⟨c,xc,_⟩ := ap_total w x h
    obtain ⟨d,xd,_⟩ := ap_total w x k
    obtain ⟨l,cd⟩ := add c d
    have mi := am_compose w ab (gh x b c p gb xc xp) ai
    have mj := am_compose w (aq_comm w ab (ad_axis w bj)) (fk x a d q fa xd xq) bj
    exact ⟨a,b,m,l,fa,gb,ab,ah_add_right w xc xd hk cd,particle_merge w cd mi mj ij⟩
  have vanish (x : X) (fx : ¬ F' x o) (gx : ¬ G' x o) (hit : Φ x x o) :
      ap_value Q e o s x o := by
    obtain ⟨a,b,m,l,fa,gb,ab,xl,ml⟩ := factor x o hit
    rcases (am_zero w ml).mp am_refl with mo|lo
    · rcases (am_zero w ab).mp mo with ao|bo
      · exact False.elim (fx ((first x o).mpr (ap_compat w ((first x a).mp fa) am_refl am_refl ao)))
      exact False.elim (gx ((second x o).mpr (ap_compat w ((second x b).mp gb) am_refl am_refl bo)))
    exact ap_swap w (ap_compat w xl am_refl am_refl lo) am_star_zero
  have so := frame_separates w basis (vanish u fu gu uu) (ap_zero w u)
    (vanish v fv gv vv) (ap_zero w v)
  intro x
  obtain ⟨z,xz⟩ := (particle_span w kc two three (test.2.1 x) x).1
  obtain ⟨_,_,_,_,_,_,_,xl,ml⟩ := factor x z xz
  have lo := ap_unique w xl (ap_compat w (ap_null w (ra_origin w) x) am_refl (am_rev so) am_refl)
  exact particle_section_rows w kc (test.2.1 x) xz ((am_zero w ml).mpr (.inr lo))

#print axioms particle_together_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

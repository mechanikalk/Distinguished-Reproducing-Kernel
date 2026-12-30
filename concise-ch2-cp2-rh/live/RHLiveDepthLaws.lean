import RHLiveDepthContrast

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f x a b c i j u v : X} {K L : X → X → X → Prop}

/-- Zero depth is precisely the origin row. Its coordinate one is the
    two-sided identity, with literal equality of scalar outputs. -/
theorem live_depth_identity (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (bx : rball Q e o x)
    (xc : Amplitude Q e o (fun i j => hs_pair Q e o false e i e j) x o c) :
    (c = e ↔ SameRow Q x o) ∧
      (∀ b, am_mul Q e o e c b ↔ b = c) ∧ (∀ b, am_mul Q e o c e b ↔ b = c) := by
  obtain ⟨pc,_,_,h,cc⟩ := live_depth_data w pin bx xc
  have rc := ad_axis w cc
  have ce := am_one_right w rc
  refine ⟨?_,fun b => ⟨fun hb => pin (rw_exact pin rc)
    (am_congr w hb am_one_left am_refl am_refl),by rintro rfl; exact am_one_left⟩,
    fun b => ⟨fun hb => pin (rw_exact pin rc) (am_congr w hb ce am_refl am_refl),
      fun eq => eq.symm ▸ ce⟩⟩
  obtain ⟨g,eg,_,zero⟩ := ball_minimum w bx (live_depth_origin w).1 h
  constructor
  · intro eq
    have row : SameRow Q c e := by rw [eq]; exact am_refl
    have te := am_congr w cc am_one_left row row
    exact zero.mp ((an_group w).cancel eg
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2 te)
  intro same
  have et := (rc_add_zero w (zero.mpr same)).mp eg
  apply pin (rw_exact pin am_unit)
  exact (rr_square_split w (am_move w cc am_refl am_refl (am_rev et)) am_one_left).resolve_right
    (fun neg => pc.2 (ro_proper w pc.1 (ro_unit w).1 neg).1)

theorem live_depth_assoc (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (pc : ro_positive Q e o c)
    (ab : am_mul Q e o a b i) (bc : am_mul Q e o b c j)
    (ic : am_mul Q e o i c u) (aj : am_mul Q e o a j v) : u = v :=
  pin (rw_exact pin (am_closed w aj (am_closed w bc (am_star_axis w (ro_self w pc.1)))))
    (am_assoc w ab bc ic aj)

/-- CDI 293–294 on radial coordinates. The graph of the depth product
    is recovered multiplication on the attained positive amplitudes.
    Associativity is on these depths, with no choice of a radial ray. -/
theorem live_depth_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    let H := fun i j => hs_pair Q e o false e i e j
    rball Q e o o ∧ Amplitude Q e o H o o e ∧
    (∀ x, rball Q e o x →
      ∃ c, (∀ a, Amplitude Q e o H x o a ↔ a = c) ∧ ro_positive Q e o c ∧
        (∃ q t, hs_read Q e o false e x e o q t ∧ am_mul Q e o c c t) ∧
        (c = e ↔ SameRow Q x o) ∧
        (∀ b, am_mul Q e o e c b ↔ b = c) ∧ (∀ b, am_mul Q e o c e b ↔ b = c)) ∧
    (∀ a b c i j u v, ro_positive Q e o c → am_mul Q e o a b i → am_mul Q e o b c j →
      am_mul Q e o i c u → am_mul Q e o a j v → u = v) ∧
    ∀ x y c d, rball Q e o x → rball Q e o y →
      Amplitude Q e o H x o c → Amplitude Q e o H y o d →
      ∃ z k, rball Q e o z ∧ Amplitude Q e o H z o k ∧
        (∀ b, am_mul Q e o c d b ↔ b = k) ∧
        ∃ a b g p q r, hs_cube Q e o c a ∧ hs_cube Q e o d b ∧ hs_cube Q e o k g ∧
          am_mul Q e o a b g ∧ am_mul Q e o a p e ∧ am_mul Q e o b q e ∧ am_mul Q e o g r e ∧
          (∀ u, Amplitude Q e o L x o u ↔ u = p) ∧ (∀ u, Amplitude Q e o L y o u ↔ u = q) ∧
          (∀ u, Amplitude Q e o L z o u ↔ u = r) ∧ am_mul Q e o p q r := by
  obtain ⟨bo,oo⟩ := live_depth_origin w
  refine ⟨bo,oo,?_,fun _ _ _ _ _ _ _ => live_depth_assoc w pin,?_⟩
  · intro x bx
    obtain ⟨c,xc,pc,data⟩ := live_depth_scale w pin bx
    exact ⟨c,xc,pc,data,live_depth_identity w pin bx ((xc c).mpr rfl)⟩
  intro x y c d bx by' xc yd
  obtain ⟨z,k,bz,zk,prod⟩ := live_depth_product w pin bx by' xc yd
  exact ⟨z,k,bz,zk,prod,live_depth_contrast w pin k' l' bx by' bz xc yd zk ((prod k).mpr rfl)⟩

#print axioms live_depth_identity
#print axioms live_depth_assoc
#print axioms live_depth_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

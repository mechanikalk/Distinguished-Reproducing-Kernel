import SignedChartReturn
import SignedFrameData

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L U V : X → X → X → Prop} {R S T : X → X → Prop}
variable {sign : Bool} {a' b' c' d' i' j' k' l' u' v' x' y' z' : X}

theorem hs_section_step (w : rw_marked Q e o f M D P)
    (sec : ∃ t, ∀ a, S a y ↔ Q a t)
    (miss : ∀ a, Radial Q y a → ¬ S a y) (step : ev_step Q x y u) (h : S x y) :
    S u y := by
  obtain ⟨t,p⟩ := sec
  have xt := (p x).mp h
  have quiet : sx_quiet Q y t := fun a r ta => miss a r ((p a).mpr (w.1 _ _ ta))
  have tq := rsl_reverse w (fun z => z x (w.1 _ _ xt)) quiet
  exact (p u).mpr ((step t tq t (.inl rfl)).mp xt)

/-- Both elementary invariances follow from the incidences in the slices. -/
theorem hs_section_test (w : rw_marked Q e o f M D P) (s : hs_sections Q R) : ev_test Q R := by
  refine ⟨?_,?_,fun x _ h => (s.2.2 x x am_unit h).elim⟩
  · intro x y u step h
    refine hs_section_step w (S := R) (s.1 y) ?_ step h
    intro a r
    have back : Radial Q a y := by
      rcases r with eq|none
      · exact .inl eq.symm
      exact .inr (fun ⟨k,ak,yk⟩ => none ⟨k,yk,ak⟩)
    exact s.2.2 a y (rw_align back)
  intro x y v step h
  exact hs_section_step w (S := fun i j => R j i) (s.2.1 x)
    (fun a r => s.2.2 x a (rw_align r)) step h

/-- In a marked frame an entire admissible predicate is read by a
    single contact on the scalar line. This includes the empty predicate. -/
theorem hs_section_scalar (w : rw_marked Q e o f M D P) (s : hs_sections Q R) :
    ∃ t, Aligned Q e t ∧ ∀ {x y a}, wa Q e f o x y a → (R x y ↔ Q a t) := by
  obtain ⟨u,col⟩ := s.1 f
  obtain ⟨t,h,_⟩ := ap_total w u e
  refine ⟨t,h.1,?_⟩
  intro x y a area
  have sym (i j : X) : Q i j ↔ Q j i := ⟨w.1 i j,w.1 j i⟩
  have point := h.2 (am_one_right w (wa_aligned w area))
  have pivot := rsh_normal w area ((raq_tests w).mp (hs_section_test w s))
  exact pivot.trans ((col a).trans ((sym a u).trans (point.trans (sym t a))))

/-- If an admissible predicate has a single occupied position, its
    rows separate all point rows. No normalization is needed. -/
theorem hs_section_separates (w : rw_marked Q e o f M D P)
    (s : hs_sections Q R) (live : ∃ i j, R i j) (eq : ∀ k, R x k ↔ R y k) : SameRow Q x y := by
  obtain ⟨t,rt,read⟩ := hs_section_scalar w s
  obtain ⟨i,j,ij⟩ := live
  obtain ⟨d,g⟩ := wa_total w i j
  have nt : ¬ SameRow Q t o := fun h =>
    (am_is_zero w).mpr h d (w.1 _ _ ((read g).mp ij))
  apply raq_separate w
  intro k a p
  obtain ⟨b,q⟩ := wa_total w y k
  have ab : SameRow Q a b := by
    apply ap_sep w (wa_aligned w p) (wa_aligned w q)
    intro r rr
    obtain ⟨c,ct⟩ := ap_divide w rt (rw_align rr) nt
    obtain ⟨l,rl,_,lc,_⟩ := am_star_total w (ad_axis w ct)
    obtain ⟨u,ku,_⟩ := am_total w rl k
    obtain ⟨m,am,_⟩ := am_total w rl a
    obtain ⟨n,bn,_⟩ := am_total w rl b
    have left := (read (raq_scale_two w p ku am)).trans (am_adjoint w lc am ct)
    have right := (read (raq_scale_two w q ku bn)).trans (am_adjoint w lc bn ct)
    exact left.symm.trans ((eq u).trans right)
  exact wa_compat w q am_refl am_refl (am_rev ab)

#print axioms hs_section_step
#print axioms hs_section_test
#print axioms hs_section_scalar
#print axioms hs_section_separates
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

import NativeNormOrder

/-! An incomparable gap forces every positive bound on the visited endpoint.
    Separation rules this out for both a live gap and its negative reciprocal. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {Q : X → X → Prop}
variable {e f o i x y : X}

theorem norm_tight (p : Spine Q e f o) (anc : Anchor Q e) (m : Mobile Q e f i)
    (t : Basis.Turning Q e f i) (cov : Basis.Coverage Q e i)
    (sep : Continuity.Separated Q e f) (hx : Adjoint Q e f x x) (hy : Adjoint Q e f y y) :
    ¬ ¬ Compares Q e x y := by
  have test {a : X} (ha : Adjoint Q e f a a) (va : Basis.Visits Q e i a)
      (la : ¬ Origin Q a) : ¬ ¬ NormSign Q e f a := by
    intro no
    exact la (sep a (fun r pr => (norm_visit_cut p anc m t ha va pr).resolve_left no))
  obtain ⟨g,s⟩ := m.panel.moves.solve p.origin hx.1 hy.1
  have hg := norm_fixed_gap p hx hy s
  intro fail
  have no : ¬ NormSign Q e f g := fun sign => fail ((norm_compare_gap p anc m s).mpr sign)
  rcases p.split hg.1 with z|live
  · exact no (norm_zero p z)
  obtain ⟨d,k,op,hd,dk,hit⟩ := norm_mate p anc m hg live
  rcases cov g k hg.1 (product_axes dk).2 hit with vg|vk
  · exact test hg vg live no
  have c : Abelian Q e f := fun {_ _ _} => m.panel.drawing_comm
  obtain ⟨ld,lk⟩ := live_factors p ((m.panel.times_iff _ _ _).mpr dk) p.unit
  obtain ⟨_,adj⟩ := adjoint_exists p (product_axes dk).2
  have hk : Adjoint Q e f k k := p.cancel_right ld (hd.inverse p adj dk) (c dk) ▸ adj
  apply test hk vk lk
  rintro (sq|⟨_,neg,sq⟩)
  · exact no (.inr ⟨_,op,square_inverse p (unit_central c) sq (c dk)⟩)
  exact no (.inl (square_inverse p (unit_central c) sq
    (Direction.opposite_product m.panel neg (sr_opp_flip m op) (c dk))))

#print axioms norm_tight
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

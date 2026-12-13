import NativeNormVisit
import NativeNormCompact

/-! Comparison uses the gap on the scalar line. An arbitrarily fine test gives either an ordered pair or an explicit ball around equality. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q t u v a b r z w k n : X}

open PencilMoves (zero_axis)
variable (p : Spine Q e f o) (anc : Anchor Q e) (m : Mobile Q e f i)
variable (turn : Basis.Turning Q e f i) (cov : Basis.Coverage Q e i)

def Compares (Q : X → X → Prop) (e x y : X) :=
  NormTest Q e x y ∨ NormTest Q e y x

def Probes (Q : X → X → Prop) (e x y : X) :=
  ∀ r, Flow.Positive Q e r → Compares Q e x y ∨ Flow.Ball Q e y x r

include p anc m

theorem norm_compare_gap (s : Plus Q e f x k y) :
    Compares Q e x y ↔ NormSign Q e f k := by
  have j := m.panel.moves
  apply (or_congr (norm_test p anc x y) (norm_test p anc y x)).trans
  constructor
  · rintro (⟨_,sq,add⟩|⟨_,sq,add⟩)
    · exact .inl (j.cancel p.origin add s ▸ sq)
    obtain ⟨_,z⟩ := j.sum_exists p.origin ((m.panel.plus_iff _ _ _).mpr s).2.1
      ((m.panel.plus_iff _ _ _).mpr add).2.1
    exact .inr ⟨_,⟨_,(norm_equal p (add_chain p s z add)).mp rfl,z⟩,sq⟩
  rintro (sq|⟨_,⟨_,hz,neg⟩,sq⟩)
  · exact .inl ⟨_,sq,s⟩
  exact .inr ⟨_,sq,Direction.Gap.ungroup m.panel s neg
    (j.plus_zero ((m.panel.plus_iff _ _ _).mpr s).1 hz)⟩

theorem norm_signed_compare (a1 : SignedRatio Q e x) (a2 : SignedRatio Q e y) :
    Compares Q e x y := by
  obtain ⟨_,s⟩ := m.panel.moves.solve p.origin (sr_axis m a1) (sr_axis m a2)
  apply (norm_compare_gap p anc m s).mpr
  obtain ⟨_,neg⟩ := m.panel.moves.solve p.origin (sr_axis m a1) (zero_axis p.origin)
  have sub := m.panel.moves.commute p.origin (Direction.Gap.ungroup m.panel
    (m.panel.moves.commute p.origin s) neg
    (m.panel.moves.plus_zero ((m.panel.plus_iff _ _ _).mpr s).2.1 p.origin))
  rcases sr_add m (sr_neg m a1 ⟨o,p.origin,neg⟩) a2 sub with z|u|⟨_,u,v⟩
  · exact norm_zero p z
  · exact .inl (norm_represented p anc (pos_rep m u))
  · exact .inr ⟨_,(m.panel.opposite_iff _ _).mp v,norm_represented p anc (pos_rep m u)⟩

include turn cov
theorem norm_probes (hx : Adjoint Q e f x x) (hy : Adjoint Q e f y y)
    (fx : Continuity.Finite Q e f x) (fy : Continuity.Finite Q e f y) : Probes Q e x y := by
  obtain ⟨_,s⟩ := m.panel.moves.solve p.origin hx.1 hy.1
  intro r pr
  exact (norm_finite_cut p anc m turn cov (norm_fixed_gap p hx hy s)
    (norm_gap_finite p m fx fy s) pr).imp (norm_compare_gap p anc m s).mpr (ball_from m s)

theorem norm_compact_probes (g : Projective.metric Q e true x y q t) : Probes Q e q t := by
  have c : Abelian Q e f := fun {_ _ _} => m.panel.drawing_comm
  obtain ⟨sq,st,add⟩ := norm_compact p anc c g
  obtain ⟨fq,ft⟩ := norm_compact_finite p anc c m sq st add
  exact norm_probes p anc m turn cov (norm_square_fixed p sq) (norm_square_fixed p st) fq ft

omit turn cov in
theorem norm_probe_unique (sep : Continuity.Separated Q e f) (rx : Radial Q e x)
    (ry : Radial Q e y) (h : Probes Q e x y) : ¬ ¬ Compares Q e x y := by
  intro no
  obtain ⟨d,s⟩ := m.panel.moves.solve p.origin rx ry
  have small : Continuity.Small Q e f d := fun r pr => ball_to m pr s ((h r pr).resolve_left no)
  have eq := (norm_equal p s).mpr (sep d small)
  exact no (.inl ((norm_test p anc _ _).mpr (eq ▸ norm_refl p rx)))

#print axioms Compares
#print axioms Probes
#print axioms norm_compare_gap
#print axioms norm_signed_compare
#print axioms norm_probes
#print axioms norm_compact_probes
#print axioms norm_probe_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

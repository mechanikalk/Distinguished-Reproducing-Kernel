import NativeFactorsDual

/-! Determine the two endpoint values and characterize every incidence before any commutation rule. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem endpoint_diagonal (h : FactorGeometry Q e f o) (x : X) : RowMeasure Q e f o x x o e :=
  (h.arithmetic.compact x x o e).mpr
    (measured_diagonal h.spine h.anchor (compact_domain h.spine h.anchor x x))

theorem endpoint_contact (h : FactorGeometry Q e f o) (v : Q x y) : RowMeasure Q e f o x y e o := by
  obtain ⟨_,_,⟨u,w,a,b,d,_,l,r,g,k,m,n,_⟩,_⟩ := h.arithmetic.values x y
  have eq := (contact_level h.spine h.anchor ((row_factor h.spine h.anchor _ _ _).mp g)).mp v
  subst a
  exact ⟨u,w,o,b,d,o,l,r,g,k,m,n,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,
    (point_shift h.spine _ _ _).mpr ((sum_laws h.spine).reversible.zero h.spine.origin e).1⟩

theorem endpoint_spread (h : FactorGeometry Q e f o) : RowSpread Q e f o x y o ↔ Q x y := by
  refine ⟨?_,fun w => ⟨_,endpoint_contact h w⟩⟩
  rintro ⟨_,_,_,a,b,d,c,_,hy,g,k,m,_,s,t,_⟩
  have p := h.spine
  have ra := factor_axis p h.anchor g
  have rb := factor_axis p h.anchor k
  have rd := product_axis (scaled_value p (factor_axis p h.anchor hy) ((point_scale p _ _ _).mp m))
  have z := p.incidence.rays.single (scaled_value p rd ((point_scale p _ _ _).mp t))
    (p.times_zero_left rd)
  have ab := scaled_value p rb ((point_scale p _ _ _).mp s)
  rcases p.split ra with l|l
  · exact (contact_level p h.anchor ((row_factor p h.anchor _ _ _).mp g)).mpr (p.pin l)
  rcases p.split rb with r|r
  · exact p.symmetric ((contact_level p h.anchor ((row_factor p h.anchor _ _ _).mp k)).mpr (p.pin r))
  exact (p.product_nonzero l r ab (z.symm ▸ p.origin)).elim


theorem endpoint_quadrance (h : FactorGeometry Q e f o) : RowQuadrance Q e f o x y e ↔ Q x y := by
  refine ⟨?_,fun w => ⟨_,endpoint_contact h w⟩⟩
  rintro ⟨t,r⟩
  have p := h.spine
  obtain ⟨_,_,_,shift,only⟩ := h.arithmetic.values x y
  obtain ⟨rfl,rfl⟩ := only _ _ r
  have s : ShiftAdd Q e f o t e e := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,v,_⟩ := r
    have rt := ((point_scale p _ _ _).mp v).1
    have d := (offset_at p _ _ _).mpr ((point_shift p _ _ _).mp shift)
    exact ⟨rt,.inl rfl,.inl rfl,d.2 rt⟩
  have m := Seed.moves p.incidence p.moves
  have b := (p.incidence.projective_plus p.moves _ _ _).mp ((shift_add p _ _ _).mp s)
  have eq := m.cancel p.origin (m.commute p.origin b) (m.plus_zero (.inl rfl) p.origin)
  exact (endpoint_spread h).mp ⟨_,eq ▸ r⟩

#print axioms endpoint_diagonal
#print axioms endpoint_contact
#print axioms endpoint_spread
#print axioms endpoint_quadrance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

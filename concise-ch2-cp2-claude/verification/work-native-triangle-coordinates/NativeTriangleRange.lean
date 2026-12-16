import NativeAxialSelectionDual

/-! The range of either reading and the sharp parameterization of the origin row. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

theorem range_squares (h : FactorGeometry Q e f o) (m : NormsCentral Q e f)
    (g : RowMeasure Q e f o x y q t) : SquareValue Q e f q ∧ SquareValue Q e f t := by
  have p := h.spine
  obtain ⟨_,ra,xx,_⟩ := form_value p true x x
  obtain ⟨_,rb,yy,_⟩ := form_value p true y y
  obtain ⟨_,rc,xy,_⟩ := form_value p true x y
  obtain ⟨_,rd,yx,_⟩ := form_value p true y x
  obtain ⟨u,den⟩ := p.product ra rb
  obtain ⟨v,cross⟩ := p.product rc rd
  obtain ⟨z,sz,gap⟩ := represented_gap h m xx yy xy yx den cross
  have sv : SquareValue Q e f v := ⟨_,_,form_hermitian p xy yx,cross⟩
  have su := square_sum p h.anchor sv sz gap
  have nu := p.product_nonzero (compact_live p h.anchor xx) (compact_live p h.anchor yy) den
  obtain ⟨_,_,_,ui,_,_⟩ := p.two_sided_inverse (product_axis den) nu
  have si := square_inverse p m su ui
  have tu := ((measure_balance p h.anchor xx yy xy yx den cross).mp g).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,sum⟩ := (h.arithmetic.compact _ _ _ _).mp g
  have tq := (p.incidence.projective_plus p.moves _ _ _).mp sum
  obtain ⟨_,qu⟩ := p.product sum.2.1 (product_axis den)
  have eq := (Seed.moves p.incidence p.moves).cancel p.origin
    (p.right_dist tq tu qu (p.unit_left (product_axis den))) gap
  exact ⟨square_product p m sz si (p.inverse_undo_right ui (eq ▸ qu)),
    square_product p m sv si (p.inverse_undo_right ui tu)⟩

theorem label_square (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (m : NormsCentral Q e f) (l : A x y a) : SquareValue Q e f a := by
  rcases vA with k|k
  · obtain ⟨_,g⟩ := (k x y a).mp l
    exact (range_squares h m g).1
  obtain ⟨_,g⟩ := (k x y a).mp l
  exact (range_squares h m g).2

theorem label_fixed (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (m : NormsCentral Q e f) (l : A x y a) : Adjoint Q e f a a := by
  obtain ⟨_,_,ax,sq⟩ := label_square h vA m l
  exact ax.product h.spine (ax.reverse h.spine) sq sq

/- At the origin the cross factor is the unit. Neither this calculation
nor its converse needs centrality of norms. -/
theorem range_equations (h : FactorGeometry Q e f o) (g : Projective.pairing Q e x x n)
    (en : Plus Q e f e n d) (val : RowMeasure Q e f o o x q t) :
    Times Q e f d t e ∧ Times Q e f d q n := by
  have p := h.spine
  have xx : Projective.form Q e true x x d := ⟨n,g,(p.incidence.projective_plus p.moves _ _ _).mpr en⟩
  have inv := ((measure_balance p h.anchor (origin_form p o) xx (origin_form p x)
    (form_origin p x) (p.unit_left en.1) (p.unit_left (.inl rfl))).mp val).1
  obtain ⟨_,_,_,dt,_,only⟩ := p.two_sided_inverse en.1 (compact_live p h.anchor xx)
  obtain rfl := only _ (.inr inv)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,sum⟩ := (h.arithmetic.compact _ _ _ _).mp val
  have tq := (p.incidence.projective_plus p.moves _ _ _).mp sum
  obtain ⟨_,dq⟩ := p.product en.1 sum.2.1
  have eq := (Seed.moves p.incidence p.moves).cancel p.origin
    (p.left_dist tq dt dq (p.unit_right en.1)) en
  exact ⟨dt,eq ▸ dq⟩

theorem origin_range (h : FactorGeometry Q e f o) (q t : X) :
    (∃ x, RowMeasure Q e f o o x q t) ↔
    ∃ n d, SquareValue Q e f n ∧ Plus Q e f e n d ∧ Times Q e f d t e ∧ Times Q e f d q n := by
  have p := h.spine
  constructor
  · rintro ⟨x,val⟩
    obtain ⟨_,rn,xx,_⟩ := pair_value p x x
    obtain ⟨_,en⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (a:=e) (.inl rfl) rn
    exact ⟨_,_,diagonal_square p h.anchor xx,en,range_equations h xx en val⟩
  rintro ⟨_,_,⟨x,_,ax,xu⟩,en,dt,dq⟩
  have xx := line_pair p ax.radial ax xu
  have nd := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr dt) p.unit).1
  obtain ⟨_,_,val,_⟩ := h.arithmetic.values o x
  obtain ⟨dt',dq'⟩ := range_equations h xx en val
  obtain rfl := cancel_factor p.incidence.rays nd dt' dt
  obtain rfl := cancel_factor p.incidence.rays nd dq' dq
  exact ⟨x,val⟩

theorem spread_range (h : FactorGeometry Q e f o) (t : X) :
    (∃ x, RowSpread Q e f o o x t) ↔
    ∃ n d, SquareValue Q e f n ∧ Plus Q e f e n d ∧ Times Q e f d t e := by
  have p := h.spine
  constructor
  · rintro ⟨x,q,val⟩
    obtain ⟨_,_,sq,en,dt,_⟩ := (origin_range h q t).mp ⟨x,val⟩
    exact ⟨_,_,sq,en,dt⟩
  rintro ⟨_,_,sq,en,dt⟩
  have nd := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr dt) p.unit).1
  obtain ⟨q,_,dq,_⟩ := p.divide_left en.1 nd ((p.incidence.projective_plus p.moves _ _ _).mpr en).2.1
  obtain ⟨_,val⟩ := (origin_range h q t).mpr ⟨_,_,sq,en,dt,dq⟩
  exact ⟨_,_,val⟩

theorem quadrance_range (h : FactorGeometry Q e f o) (q : X) :
    (∃ x, RowQuadrance Q e f o o x q) ↔
    ∃ n d, SquareValue Q e f n ∧ Plus Q e f e n d ∧ Times Q e f d q n := by
  have p := h.spine
  constructor
  · rintro ⟨x,t,val⟩
    obtain ⟨_,_,sq,en,_,dq⟩ := (origin_range h q t).mp ⟨x,val⟩
    exact ⟨_,_,sq,en,dq⟩
  rintro ⟨n,d,⟨x,_,ax,xu⟩,en,dq⟩
  have xx : Projective.form Q e true x x d :=
    ⟨_,line_pair p ax.radial ax xu,(p.incidence.projective_plus p.moves _ _ _).mpr en⟩
  obtain ⟨t,_,dt,_⟩ := p.divide_left en.1 (compact_live p h.anchor xx) (.inl rfl)
  obtain ⟨_,val⟩ := (origin_range h q t).mpr ⟨_,_,⟨_,_,ax,xu⟩,en,dt,dq⟩
  exact ⟨_,_,val⟩

#print axioms range_squares
#print axioms label_square
#print axioms label_fixed
#print axioms range_equations
#print axioms origin_range
#print axioms spread_range
#print axioms quadrance_range
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

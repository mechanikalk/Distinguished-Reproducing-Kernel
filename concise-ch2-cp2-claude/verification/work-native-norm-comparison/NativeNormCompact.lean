import NativeNormSign

/-! The compact Gram gap and the cross norm give two represented parts of the unit.
    Multiplying each comparison with the unit by its lower endpoint bounds the squared size. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {Q : X → X → Prop}
variable {e f o i x y q t : X}

variable (p : Spine Q e f o) (anc : Anchor Q e) (c : Abelian Q e f)
include p anc c

theorem norm_compact (h : Projective.metric Q e true x y q t) :
    SquareValue Q e f q ∧ SquareValue Q e f t ∧ Plus Q e f t q e := by
  obtain ⟨_,_,_,_,_,_,xx,yy,xy,yx,u,nh,w,m,s⟩ :=
    (read_gram p anc (A:=Projective.form Q e true) (sign:=true)
      (fun _ _ _ => Iff.rfl) x y q t).mpr h
  have times := p.incidence.projective_times p.moves
  have conv := fun a b d => (centre_mul p a b d).trans (times a b d)
  have prod := (conv _ _ _).mp u
  have cross := (conv _ _ _).mp w
  have mul := (conv _ _ _).mp m
  have add := p.incidence.projective_plus p.moves
  have sum := (add _ _ _).mp ((shift_add p _ _ _).mp s)
  have cent : NormsCentral Q e f := unit_central c
  have g := factor_geometry (start_iff.mpr ((commute_presents p).mpr ⟨anc,(commute_abelian p).mpr c⟩))
  obtain ⟨_,sg,gap⟩ := represented_gap g cent xx yy xy yx prod cross
  obtain ⟨_,ax,sx⟩ := xx
  obtain ⟨_,ay,sy⟩ := yy
  have left := square_sum p anc (unit_square p) (diagonal_square p anc ax) ((add _ _ _).mp sx)
  have right := square_sum p anc (unit_square p) (diagonal_square p anc ay) ((add _ _ _).mp sy)
  have den := square_product p cent left right prod
  have st := square_remove p cent den nh (c mul) ⟨_,_,form_hermitian p xy yx,cross⟩
  obtain ⟨_,sq,k⟩ := (norm_mul_iff p cent den nh (c mul)
    (p.unit_right (product_axes mul).2)).mp ⟨_,sg,gap⟩
  exact ⟨(Seed.moves p.incidence p.moves).cancel p.origin k sum ▸ sq,st,sum⟩

theorem norm_compact_finite (m : Mobile Q e f i) (sq : SquareValue Q e f q)
    (st : SquareValue Q e f t) (sum : Plus Q e f t q e) :
    Continuity.Finite Q e f q ∧ Continuity.Finite Q e f t := by
  have finite {a : X} (sa : SquareValue Q e f a) (le : NormBelow Q e f a e) :
      Continuity.Finite Q e f a := by
    have adj := norm_square_fixed p sa
    obtain ⟨_,aa⟩ := p.product adj.1 adj.1
    have step := norm_mul p (unit_central c) sa aa (p.unit_right adj.1) le
    obtain ⟨_,⟨_,_,hz,mz⟩,gap⟩ := norm_trans p anc step le
    exact ⟨e,pos_unit m,_,_,⟨_,adjoint_conjugate p anc adj,aa⟩,
      ⟨_,_,adjoint_conjugate p anc (hz.reverse p),mz⟩,gap⟩
  exact ⟨finite sq ⟨_,st,(Seed.moves p.incidence p.moves).commute p.origin sum⟩,
    finite st ⟨_,sq,sum⟩⟩

#print axioms norm_compact
#print axioms norm_compact_finite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

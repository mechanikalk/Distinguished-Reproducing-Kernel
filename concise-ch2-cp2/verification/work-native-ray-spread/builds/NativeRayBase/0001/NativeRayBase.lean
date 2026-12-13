import NativeNormBook

/-! A measurement of two directions through the recovered origin. The Gram entries are the unshifted incidence pairing. The first output is the spread and the second is the normalized overlap. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n : X}

variable {d h j l : X}

def RayReading (Q : X → X → Prop) (e x y s t : X) :=
  ∃ a b j l d h, Projective.pairing Q e x x a ∧ Projective.pairing Q e y y b ∧
    Projective.pairing Q e x y j ∧ Projective.pairing Q e y x l ∧
    Projective.times Q e a b d ∧ ¬ Origin Q d ∧ Projective.times Q e j l h ∧
    Projective.times Q e t d h ∧ Projective.plus Q e t s e

def RaySpread (Q : X → X → Prop) (e x y s : X) := ∃ t, RayReading Q e x y s t

variable (p : Spine Q e f o)
include p

theorem ray_balance (xx : Projective.pairing Q e x x a) (yy : Projective.pairing Q e y y b)
    (xy : Projective.pairing Q e x y j) (yx : Projective.pairing Q e y x l)
    (den : Times Q e f a b d) (cross : Times Q e f j l h) :
    RayReading Q e x y s t ↔ ¬ Origin Q d ∧ Times Q e f t d h ∧ Plus Q e f t s e := by
  have mul := p.incidence.projective_times p.moves
  have add := p.incidence.projective_plus p.moves
  constructor
  · rintro ⟨_,_,_,_,_,_,xa,yb,xj,yl,ab,live,jl,td,ts⟩
    obtain rfl := pair_unique p xa xx
    obtain rfl := pair_unique p yb yy
    obtain rfl := pair_unique p xj xy
    obtain rfl := pair_unique p yl yx
    obtain rfl := p.incidence.rays.single ((mul _ _ _).mp ab) den
    obtain rfl := p.incidence.rays.single ((mul _ _ _).mp jl) cross
    exact ⟨live,(mul _ _ _).mp td,(add _ _ _).mp ts⟩
  rintro ⟨live,td,ts⟩
  exact ⟨_,_,_,_,_,_,xx,yy,xy,yx,(mul _ _ _).mpr den,live,(mul _ _ _).mpr cross,
    (mul _ _ _).mpr td,(add _ _ _).mpr ts⟩

theorem ray_live (r : RayReading Q e x y s t) : (¬ Origin Q x) ∧ ¬ Origin Q y := by
  obtain ⟨_,_,_,_,_,_,xx,yy,_,_,ab,live,_⟩ := r
  obtain ⟨lx,ly⟩ := live_factors p ab live
  exact ⟨(diagonal_live p xx).mpr lx,(diagonal_live p yy).mpr ly⟩

theorem ray_flip (c : Abelian Q e f) (r : RayReading Q e x y s t) :
    RayReading Q e y x s t := by
  obtain ⟨_,_,_,_,_,_,xx,yy,xy,yx,ab,live,jl,td,ts⟩ := r
  have mul := p.incidence.projective_times p.moves
  exact ⟨_,_,_,_,_,_,yy,xx,yx,xy,(mul _ _ _).mpr (c ((mul _ _ _).mp ab)),live,
    (mul _ _ _).mpr (c ((mul _ _ _).mp jl)),td,ts⟩

theorem ray_single (r : RayReading Q e x y s t) (k : RayReading Q e x y u v) :
    s=u ∧ t=v := by
  obtain ⟨_,_,_,_,_,_,xx,yy,xy,yx,ab,live,jl,td,ts⟩ := r
  have mul := p.incidence.projective_times p.moves
  obtain ⟨_,vd,vu⟩ := (ray_balance p xx yy xy yx ((mul _ _ _).mp ab) ((mul _ _ _).mp jl)).mp k
  obtain rfl := p.cancel_right live ((mul _ _ _).mp td) vd
  exact ⟨(Seed.moves p.incidence p.moves).cancel p.origin
    ((p.incidence.projective_plus p.moves _ _ _).mp ts) vu,rfl⟩

#print axioms RayReading
#print axioms RaySpread
#print axioms ray_balance
#print axioms ray_live
#print axioms ray_flip
#print axioms ray_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

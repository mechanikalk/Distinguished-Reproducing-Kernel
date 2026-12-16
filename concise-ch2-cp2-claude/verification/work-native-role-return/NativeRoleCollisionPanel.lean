import NativeRoleCollisionShear

/-! A loop that moves its reading constructs a witness of noncommutation.
Only the products needed by the given path are tested. -/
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

theorem ShearPath.conflict_or_area (p : Spine Q e f o)
    (path : ShearPath Q e x y u v) (ar : Area Q e f x y z) :
    OrderConflict Q e f ∨ Area Q e f u v z := by
  refine path (fun a b => OrderConflict Q e f ∨ Area Q e f a b z)
    ⟨fun col h => h.elim Or.inl (fun r => conflict_or_first p r col),
     fun col h => h.elim Or.inl (fun r => conflict_or_second p r col),?_⟩ (.inr ar)
  intro a b h
  rcases h with bad|r
  · exact .inl bad
  rcases conflict_or_flat p a with bad|k
  · exact .inl bad
  exact area_single p k r ▸ conflict_or_flat p b

theorem PanelMove.conflict_or_product (p : Spine Q e f o)
    (step : PanelMove Q e f o a b c d) (ab : Times Q e f a b z) :
    OrderConflict Q e f ∨ Times Q e f c d z := by
  obtain ⟨_,_,_,_,gx,gy,gu,gv,path⟩ := step
  have ops := Seed.moves p.incidence p.moves
  have ar := (area_by_columns p gx gy ab (p.times_zero_left (zero_axis p.origin)) z).mpr
    (ops.commute p.origin (ops.plus_zero (product_axis ab) p.origin))
  rcases path.conflict_or_area p ar with h|r
  · exact .inl h
  exact .inr ((area_product_iff p _ _ _).mp ⟨_,_,_,p.origin,gu,gv,r⟩)

theorem PanelMove.conflict (p : Spine Q e f o) (loop : PanelMove Q e f o t e w e)
    (ne : t≠w) : OrderConflict Q e f := by
  obtain ⟨_,_,_,_,gt,_,gw,_⟩ := id loop
  rcases loop.conflict_or_product p (p.unit_right gt.1) with h|k
  · exact h
  exact (ne (p.incidence.rays.single k (p.unit_right gw.1))).elim

theorem Expansion.origin_conflict {B : X → Prop} (g : Expansion Q K e f o B)
    (k : K o y w) (ne : e≠w) : OrderConflict Q e f :=
  ((g.origin_loop y w).mp k).conflict g.spine ne

theorem no_order_conflict (p : Spine Q e f o) :
    ¬ OrderConflict Q e f ↔ Abelian Q e f := by
  constructor
  · intro no x y z xy
    exact (conflict_or_swap p xy).resolve_left no
  rintro c ⟨_,_,_,_,xy,yx,ne⟩
  exact ne (p.incidence.rays.single (c xy) yx)

#print axioms ShearPath.conflict_or_area
#print axioms PanelMove.conflict_or_product
#print axioms PanelMove.conflict
#print axioms Expansion.origin_conflict
#print axioms no_order_conflict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

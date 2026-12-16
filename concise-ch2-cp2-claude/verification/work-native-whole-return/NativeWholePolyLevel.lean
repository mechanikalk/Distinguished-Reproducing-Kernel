import NativeWholePolyDiff

/-! Multiplying by a translated variable and adding a constant raises degree by one. -/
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
variable {h : X} {F G H : X → X → Prop} {L : (X → X → Prop) → Prop}

def PolyUnit (e : X) (F : X → X → Prop) := ∀ t z, F t z ↔ z=e

theorem poly_grow_total (p : Spine Q e f o) (hF : PolyTotal Q e F)
    (rx : Radial Q e x) (ra : Radial Q e a) : PolyTotal Q e (PolyGrow Q e f x a F) := by
  have ops := Seed.moves p.incidence p.moves
  intro t rt
  obtain ⟨v,rv,fv⟩ := hF t rt
  obtain ⟨u,tx⟩ := ops.sum_exists p.origin rt rx
  obtain ⟨w,vu⟩ := p.product rv tx.1
  obtain ⟨z,aw⟩ := ops.sum_exists p.origin ra (product_axis vu)
  exact ⟨z,aw.1,v,u,w,fv,tx,vu,aw⟩

theorem poly_unit_level (p : Spine Q e f o) : PolyLevel Q e f (PolyUnit e) := by
  have ops := Seed.moves p.incidence p.moves
  have total (F : X → X → Prop) (g : PolyUnit e F) : PolyTotal Q e F :=
    fun t _ => ⟨e,.inl rfl,(g t e).mpr rfl⟩
  refine ⟨total,?_,?_⟩
  · intro F G hf hg _ _ _ t _ u v _ _ fu gv
    exact ((hf t u).mp fu).trans ((hg t v).mp gv).symm
  intro F hf x a rx ra
  refine ⟨poly_grow_total p (total F hf) rx ra,?_⟩
  intro m rm
  obtain ⟨i,ix⟩ := ops.sum_exists p.origin rm rx
  obtain ⟨b,bi⟩ := ops.sum_exists p.origin ra ix.1
  refine ⟨b,F,bi.1,⟨e,i,i,(hf _ _).mpr rfl,ix,p.unit_left ix.1,bi⟩,hf,?_⟩
  rintro t h v u w mh ⟨_,_,_,ft,tx,prod,av⟩ hu times
  have rh := ((p.incidence.projective_plus p.moves _ _ _).mpr mh).2.1
  have ih := p.plus_medial ix (ops.plus_zero rh p.origin) mh (ops.plus_zero rx p.origin) tx
  obtain rfl := (hf _ _).mp ft
  obtain rfl := (hf _ _).mp hu
  obtain rfl := p.incidence.rays.single prod (p.unit_left tx.1)
  obtain rfl := p.incidence.rays.single times (p.unit_right rh)
  exact p.plus_medial bi (ops.commute p.origin (ops.plus_zero rh p.origin))
    (ops.plus_zero ra p.origin) ih av

/- If F(t) = b + (t−m)G(t), then a + F(t)(t+x) has quotient b + G(t)(t+x). -/
theorem poly_next_level (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (l : PolyLevel Q e f L) : PolyLevel Q e f (PolyNext Q e f L) := by
  have ops := Seed.moves p.incidence p.moves
  refine ⟨fun _ hf => hf.1,poly_next_separates p a l,?_⟩
  intro F hf x k rx rk
  refine ⟨poly_grow_total p hf.1 rx rk,?_⟩
  intro m rm
  obtain ⟨b,G,rb,fb,lg,dg⟩ := hf.2 m rm
  obtain ⟨i,ix⟩ := ops.sum_exists p.origin rm rx
  obtain ⟨d,bi⟩ := p.product rb ix.1
  obtain ⟨z,kd⟩ := ops.sum_exists p.origin rk (product_axis bi)
  refine ⟨z,PolyGrow Q e f x b G,kd.1,⟨b,i,d,fb,ix,bi,kd⟩,l.grow G lg x b rx rb,?_⟩
  rintro t h V Y W mh ⟨v,q,_,ft,tx,vq,kv⟩ ⟨u,_,_,gu,tx',uq,dy⟩ hyp
  obtain rfl := p.incidence.single p.moves tx tx'
  have rh := (product_axes hyp).1
  have ih := p.plus_medial ix (ops.plus_zero rh p.origin) mh (ops.plus_zero rx p.origin) tx
  obtain ⟨r,hu⟩ := p.product rh (product_axes uq).1
  obtain ⟨_,bh⟩ := p.product rb rh
  obtain ⟨_,bq⟩ := p.product rb tx.1
  obtain ⟨_,rq⟩ := p.product (product_axis hu) tx.1
  have s1 := p.left_dist ih bi bh bq
  have s2 := p.right_dist (dg _ _ _ _ _ mh ft gu hu) bq rq vq
  have s3 := p.left_dist dy (c bh) (mul_chain p hu uq rq) hyp
  have s4 := p.plus_medial (ops.plus_zero (product_axis bi) p.origin) s3 s1
    (ops.commute p.origin (ops.plus_zero (product_axis rq) p.origin)) s2
  exact p.plus_medial kd (ops.commute p.origin (ops.plus_zero (product_axis hyp) p.origin))
    (ops.plus_zero rk p.origin) s4 kv

#print axioms PolyUnit
#print axioms poly_grow_total
#print axioms poly_unit_level
#print axioms poly_next_level
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

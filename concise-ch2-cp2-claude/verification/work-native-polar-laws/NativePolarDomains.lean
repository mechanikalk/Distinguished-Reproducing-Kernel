import NativePolarDefinite
import NativePolarReciprocal

/-! The two signs share all their point drawings. The compact sign
never loses a denominator. For the other sign the excluded points
are precisely those on the unit diagonal. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial Plus Times Conjugate Pairing)
variable {X : Type} {Q : X → X → Prop} {e f i x y z : X}

namespace PencilMoves
variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)
include p r pr

theorem product_nonzero (prod : Times Q e f x y z) :
    ¬ Origin Q z ↔ ¬ Origin Q x ∧ ¬ Origin Q y := by
  refine ⟨p.factors_nonzero r pr prod,?_⟩
  rintro ⟨hx,hy⟩ hz
  have rx : Radial Q e x := by obtain ⟨_,_,a,_⟩ := prod; exact a.1
  have zero : Times Q e f x z z :=
    ⟨x,e,p.on_axis rx hz,p.on_axis (.inl rfl) hz,rx⟩
  exact hy ((cancel_factor (p.full_rays r pr) hx zero prod) ▸ hz)

theorem null_iff_unit (hz : SignedForm Q e f false x x z) :
    Origin Q z ↔ Pairing Q e f x x e := by
  obtain ⟨a,ha,add⟩ := hz
  change Plus Q e f a z e at add
  constructor
  · intro ho
    have ra : Radial Q e a := by obtain ⟨_,_,_,g,_⟩ := add; exact g.1
    exact (p.single ho (p.plus_zero ra ho) add) ▸ ha
  · intro he
    obtain rfl := p.pairing_unique r pr he ha
    obtain ⟨_,ho⟩ := r.origin
    exact (p.cancel ho (p.plus_zero (.inl rfl) ho) add) ▸ ho

theorem negative_domain (x y : X) :
    MetricDomain Q e f false x y ↔ ¬ Pairing Q e f x x e ∧ ¬ Pairing Q e f y y e := by
  constructor
  · rintro ⟨_,⟨_,ha,_,hb,prod⟩,hn⟩
    obtain ⟨nx,ny⟩ := p.factors_nonzero r pr prod hn
    exact ⟨fun h => nx ((p.null_iff_unit r pr ha).mpr h),
      fun h => ny ((p.null_iff_unit r pr hb).mpr h)⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨d,a,ha,b,hb,prod⟩ := p.denominator_exists r pr false x y
    exact ⟨d,⟨a,ha,b,hb,prod⟩,(p.product_nonzero r pr prod).mpr
      ⟨fun h => hx ((p.null_iff_unit r pr ha).mp h),
        fun h => hy ((p.null_iff_unit r pr hb).mp h)⟩⟩

#print axioms product_nonzero
#print axioms null_iff_unit
#print axioms negative_domain
end PencilMoves

namespace LocalBook.Three
variable (h : Three Q e f i)
include h

theorem compact_diagonal (hz : SignedForm Q e f true x x z) : ¬ Origin Q z := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨w,⟨a,b,c,d,j,k,u,v,hx,hy,ha,hb,mu,mv,add⟩,one⟩ := hz
  obtain ⟨rfl,rfl⟩ := p.point_labels r hx hy
  obtain ⟨A,ta⟩ := h.track_axis ha.1
  obtain ⟨B,tb⟩ := h.track_axis hb.1
  obtain ⟨_,tj,cj⟩ := h.track_star ta
  obtain ⟨_,tk,ck⟩ := h.track_star tb
  obtain rfl := r.functional p.grid r.origin p.make ha cj
  obtain rfl := r.functional p.grid r.origin p.make hb ck
  obtain ⟨_,tu,pu⟩ := h.track_mul ta tj
  obtain ⟨_,tv,pv⟩ := h.track_mul tb tk
  obtain rfl := (p.full_rays r s).single mu pu
  obtain rfl := (p.full_rays r s).single mv pv
  obtain ⟨_,te,plus⟩ := h.track_add Written.one.tracks tu
  obtain ⟨_,tt,sum⟩ := h.track_add te tv
  exact p.add_assoc r s h.no_box plus add sum one ▸ h.track_nonzero tt (polar_pair_sequence A B)

theorem compact_total (x y : X) : MetricDomain Q e f true x y := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨d,a,ha,b,hb,prod⟩ := p.denominator_exists r s true x y
  exact ⟨d,⟨a,ha,b,hb,prod⟩,(p.product_nonzero r s prod).mpr
    ⟨h.compact_diagonal ha,h.compact_diagonal hb⟩⟩

theorem hyperbolic_domain (x y : X) :
    MetricDomain Q e f false x y ↔ ¬ Pairing Q e f x x e ∧ ¬ Pairing Q e f y y e := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  exact p.negative_domain r s x y

#print axioms compact_diagonal
#print axioms compact_total
#print axioms hyperbolic_domain
end LocalBook.Three
end Concise.NativeIncidenceDiagram

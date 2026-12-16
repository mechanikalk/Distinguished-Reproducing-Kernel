import NativeProfileBound
import NativeProfilePathLanguage

/-! Evaluate the path polynomial on radial points. On finite inputs
its value is positive and the unique reciprocal is at most one.
The witnesses for a rapid sequence are obtained one index at a time. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Plus Times Inverse Conjugate)
open PencilMoves (product_axis drawn_axis)
variable {X : Type} {Q : X → X → Prop} {e f i u v w a b c z y j t : X}

theorem path_value (h : Three Q e f i) (ru : Radial Q e u) (rv : Radial Q e v) :
    ∃ z, PathSum Q e f u v z := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,mul⟩ := p.product_exists r s ru rv
  obtain ⟨_,cu⟩ := p.conjugate_exists r ru
  obtain ⟨_,cw⟩ := p.conjugate_exists r (product_axis mul)
  obtain ⟨_,nu⟩ := p.product_exists r s cu.2.1 ru
  obtain ⟨_,nw⟩ := p.product_exists r s cw.2.1 (product_axis mul)
  obtain ⟨_,sum⟩ := p.sum_exists ho (product_axis nu) (product_axis nw)
  obtain ⟨_,total⟩ := p.sum_exists ho (.inl rfl) sum.1
  exact ⟨_,_,_,_,_,mul,⟨_,cu,nu⟩,⟨_,cw,nw⟩,sum,total⟩

theorem path_single (h : Three Q e f i) (g : PathSum Q e f u v z)
    (k : PathSum Q e f u v t) : z=t := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,_,_,m,⟨_,ca,na⟩,⟨_,cb,nb⟩,sum,total⟩ := g
  obtain ⟨_,_,_,_,m',⟨_,ca',na'⟩,⟨_,cb',nb'⟩,sum',total'⟩ := k
  have single := p.full_rays r s
  obtain rfl := single.single m m'
  obtain rfl := r.functional p.grid r.origin p.make ca ca'
  obtain rfl := r.functional p.grid r.origin p.make cb cb'
  obtain rfl := single.single na na'
  obtain rfl := single.single nb nb'
  obtain rfl := p.single ho sum sum'
  exact p.single ho total total'

theorem path_product (h : Three Q e f i) (m : Times Q e f u v w)
    (nu : NormGraph Q e f u a) (nv : NormGraph Q e f v b) (nw : NormGraph Q e f w c) :
    Times Q e f a b c := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,cu,tu⟩ := nu
  obtain ⟨_,cv,tv⟩ := nv
  obtain ⟨_,cw,tw⟩ := nw
  exact p.norm_scale r s h.no_box h.drawing_comm cu cv cw m
    (h.drawing_comm tu) (h.drawing_comm tv) (h.drawing_comm tw)

theorem bound (h : Three Q e f i) (du : Drawn Q e f i u)
    (dv : Drawn Q e f i v) (g : PathSum Q e f u v z) :
    PositiveRatio Q e f z ∧ ∃ y, Certificate Q e f i z y := by
  obtain ⟨_,_,_,_,m,nu,nw,sum,total⟩ := g
  exact reciprocal h (h.nonneg_sum (h.drawn_norm_nonnegative du nu)
    (h.drawn_norm_nonnegative (du.product dv m) nw) sum) total

theorem bound_exists (h : Three Q e f i) (du : Drawn Q e f i u) (dv : Drawn Q e f i v) :
    ∃ z y, PathSum Q e f u v z ∧ PositiveRatio Q e f z ∧ Certificate Q e f i z y := by
  have r := h.ground.2.reflection
  obtain ⟨_,sum⟩ := path_value h (drawn_axis r du) (drawn_axis r dv)
  obtain ⟨pos,_,cert⟩ := bound h du dv sum
  exact ⟨_,_,sum,pos,cert⟩

theorem rapid_bound (h : Three Q e f i) {a b : Nat → X}
    (ha : PointRapid Q e f i a) (hb : PointRapid Q e f i b) (n : Nat) :
    ∃ z y, PathSum Q e f (a n) (b n) z ∧ PositiveRatio Q e f z ∧ Certificate Q e f i z y :=
  bound_exists h (rapid_drawn ha n) (rapid_drawn hb n)

#print axioms path_value
#print axioms path_single
#print axioms path_product
#print axioms bound
#print axioms bound_exists
#print axioms rapid_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile

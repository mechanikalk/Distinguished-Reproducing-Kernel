import NativePolarRight

/-! A zero diagonal with a nonzero first label would give a
self-incident point on the radial by dividing the second label
by the first. The assumptions on commutation and self-incidence
are confined to the marked radial. -/
set_option genInjectivity false
set_option maxHeartbeats 2100000
namespace Concise.NativeIncidenceDiagram.PencilMoves
open NativeIncidencePlane (Origin Radial Conjugate Pairing Times Plus)
variable {X : Type} {Q : X → X → Prop} {e f i a b t A B T u v w : X}
variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)
variable (hb : ¬ Box Q)
variable (comm : ∀ {x y z}, Times Q e f x y z → Times Q e f y x z)
include p r pr hb comm

/-- If b = a·t, its squared norm is the product of the two
squared norms. Only the interchange of t with conjugate a is used. -/
theorem norm_scale (ha : Conjugate Q e f a A) (ht : Conjugate Q e f t T)
    (hb' : Conjugate Q e f b B) (atb : Times Q e f a t b)
    (ua : Times Q e f a A u) (wt : Times Q e f t T w) (vb : Times Q e f b B v) :
    Times Q e f u w v := by
  have star := (p.conj_times r ha ht hb').mp atb
  obtain ⟨m,hm⟩ := p.product_exists r pr ht.1 ha.2.1
  obtain ⟨n,hn⟩ := p.product_exists r pr ha.1 (product_axis hm)
  obtain ⟨_,hk⟩ := p.product_exists r pr hb'.1 ha.2.1
  obtain ⟨_,hj⟩ := p.product_exists r pr (product_axis ua) ht.1
  have bn : Times Q e f b A n := p.mul_assoc r pr hb atb hm hk hn ▸ hk
  have un : Times Q e f u t n := p.mul_assoc r pr hb ua (comm hm) hj hn ▸ hj
  obtain ⟨_,hl⟩ := p.product_exists r pr (product_axis hn) ht.2.1
  obtain ⟨_,hf⟩ := p.product_exists r pr (product_axis ua) (product_axis wt)
  have lv := p.mul_assoc r pr hb bn star hl vb
  have lf := p.mul_assoc r pr hb un wt hl hf
  exact lf.symm.trans lv ▸ hf

theorem diagonal_origin (clean : ∀ x, Radial Q e x → ¬ Q x x)
    {x z : X} (h : Pairing Q e f x x z) : Origin Q z ↔ Origin Q x := by
  refine ⟨?_,fun hx => (p.axis_anisotropy r pr (zero_axis hx) h).mpr hx⟩
  intro hz
  obtain ⟨a,b,c,d,A,B,u,v,g,l,ha,hb',ua,vb,sum⟩ := h
  obtain ⟨rfl,rfl⟩ := p.point_labels r g l
  have ur := product_axis ua
  have az : Origin Q a := by
    intro k hit
    have an : ¬ Origin Q a := fun h => h k hit
    have un : ¬ Origin Q u := fun hu => an ((p.norm_zero r pr ha ua).mp hu)
    obtain ⟨t,rt,atb,_⟩ := p.divide pr ha.1 an hb'.1
    obtain ⟨T,ht⟩ := p.conjugate_exists r rt
    obtain ⟨w,wt⟩ := p.product_exists r pr rt ht.2.1
    have uw := p.norm_scale r pr hb comm ha ht hb' atb ua wt vb
    obtain ⟨j,hj⟩ := p.sum_exists hz (.inl rfl) (product_axis wt)
    obtain ⟨_,hk⟩ := p.product_exists r pr ur hj.1
    have eq := p.single hz (p.left_dist r pr hb hj (p.times_one r ur) uw hk) sum
    have uz : Times Q e f u z z := ⟨u,e,p.on_axis ur hz,p.on_axis (.inl rfl) hz,ur⟩
    have jz : j=z := cancel_factor (p.full_rays r pr) un (eq ▸ hk) uz
    exact clean t rt ((ht.2.2 t rt).mpr ⟨w,wt,z,hz,jz ▸ hj⟩)
  have zu := (p.norm_zero r pr ha ua).mpr az
  have zv := p.single hz sum (p.commute hz (p.plus_zero (product_axis vb) zu))
  have bz := (p.norm_zero r pr hb' vb).mp (zv ▸ hz)
  exact (p.grid.strip a b x bz g).symm ▸ az

#print axioms norm_scale
#print axioms diagonal_origin
end Concise.NativeIncidenceDiagram.PencilMoves

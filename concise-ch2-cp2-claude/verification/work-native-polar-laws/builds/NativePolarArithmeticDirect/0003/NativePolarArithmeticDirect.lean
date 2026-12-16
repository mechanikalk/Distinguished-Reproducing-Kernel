import NativePolarDefinite

/-! Evaluate the scalar graphs using the incidence moves. Only
multiplicative commutativity needs the reading argument. The
exponent iterates the geometric product from the marked unit. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Radial Origin Plus Times Difference Opposite Power Bit Both EitherBit)
variable {X : Type} {Q : X → X → Prop} {e f i x y z s a b : X}

namespace PencilMoves

private theorem same_graph {A B : X → Prop} (ha : ∃ x, A x) (hb : ∃ y, B y)
    (equal : ∀ {x y}, A x → B y → x=y) : A z ↔ B z := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  exact ⟨fun t => (equal t hy).symm ▸ hy,fun t => equal hx t ▸ hx⟩

variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)
include p r pr

theorem power_value (hx : Radial Q e x) (n : Nat) : AxisValue Q e (Power Q e f x n) := by
  refine Nat.rec (motive := fun k => AxisValue Q e (Power Q e f x k))
    ⟨e,.inl rfl,⟨hx,rfl⟩,fun _ h => h.2⟩ ?_ n
  rintro k ⟨y,hy,t,unique⟩
  obtain ⟨z,hz⟩ := p.product_exists r pr hy hx
  refine ⟨z,product_axis hz,⟨y,t,hz⟩,?_⟩
  rintro _ ⟨u,hu,hw⟩
  exact (p.full_rays r pr).single (unique u hu ▸ hw) hz

private theorem gates (hx : Bit Q e x) (hy : Bit Q e y)
    (hs : Plus Q e f x y s) (ha : Times Q e f x y a) (hb : Plus Q e f a b s) (z : X) :
    (Both Q e f x y z ↔ z=a) ∧ (EitherBit Q e f x y z ↔ z=b) := by
  obtain ⟨_,ho⟩ := r.origin
  have ray := p.full_rays r pr
  refine ⟨⟨fun h => ray.single h.2.2 ha,fun eq => ⟨hx,hy,eq.symm ▸ ha⟩⟩,
    ?_,fun eq => ⟨hx,hy,s,a,hs,ha,eq.symm ▸ hb⟩⟩
  rintro ⟨_,_,_,_,u,v,w⟩
  obtain rfl := p.single ho u hs
  obtain rfl := ray.single v ha
  exact p.cancel ho w hb

theorem arithmetic (hb : ¬ Box Q)
    (comm : ∀ {x y z}, Times Q e f x y z → Times Q e f y x z) :
    ArithmeticLaws Q e f := by
  obtain ⟨o,ho⟩ := r.origin
  have er : Radial Q e e := .inl rfl
  have right_zero {x o : X} (hx : Radial Q e x) (hz : Origin Q o) : Times Q e f x o o :=
    ⟨x,e,p.on_axis hx hz,p.on_axis er hz,hx⟩
  refine ⟨⟨o,ho,zero_axis ho,fun eq => p.unit_from_reflection r (eq ▸ ho),
    fun _ h => p.zero_unique h ho⟩,er,?_,?_,?_,?_,?_,fun _ n hx => p.power_value r pr hx n,
    fun _ _ hz hx => ⟨p.plus_zero hx hz,p.times_one r hx,right_zero hx hz⟩,
    fun _ _ _ _ _ => ⟨⟨p.commute ho,p.commute ho⟩,⟨comm,comm⟩⟩,?_,?_,?_,?_,
    fun _ _ => p.conj_involutive r pr hb,
    fun _ _ _ _ _ _ u v w => ⟨p.conj_plus r u v w,p.conj_times r u v w⟩,?_⟩
  · intro x y hx hy
    obtain ⟨z,t⟩ := p.sum_exists ho hx hy
    exact ⟨z,t.1,t,fun _ u => p.single ho u t⟩
  · intro x y hx hy
    obtain ⟨z,t⟩ := p.product_exists r pr hx hy
    exact ⟨z,product_axis t,t,fun _ u => (p.full_rays r pr).single u t⟩
  · intro x y hx hy
    obtain ⟨z,t⟩ := p.solve ho hy hx
    exact ⟨z,((p.vertical ho).mpr t).axes.2.1,t,fun _ u => p.cancel ho u t⟩
  · intro x hx
    obtain ⟨z,t⟩ := p.solve ho hx (zero_axis ho)
    refine ⟨z,((p.vertical ho).mpr t).axes.2.1,⟨o,ho,t⟩,?_⟩
    rintro _ ⟨_,hu,v⟩
    exact p.cancel ho (p.zero_unique hu ho ▸ v) t
  · intro x hx
    obtain ⟨z,t⟩ := p.conjugate_exists r hx
    exact ⟨z,t.2.1,t,fun _ u => r.functional p.grid r.origin p.make u t⟩
  · intro x y z s t w hx _ hz hs ht
    exact same_graph (p.sum_exists ho hs.1 hz) (p.sum_exists ho hx ht.1)
      (p.add_assoc r pr hb hs ht)
  · intro x y z s t w hx _ hz hs ht
    exact same_graph (p.product_exists r pr (product_axis hs) hz)
      (p.product_exists r pr hx (product_axis ht)) (p.mul_assoc r pr hb hs ht)
  · intro x y z s a b t hx _ _ hs ha hbx
    have dist := fun {u} (hu : Times Q e f x s u) => p.left_dist r pr hb hs ha hbx hu
    exact same_graph (p.product_exists r pr hx hs.1)
      (p.sum_exists ho (product_axis ha) (product_axis hbx)) (fun u v => p.single ho (dist u) v)
  · rintro x y n z hx hy ⟨o',ho',t⟩
    have nr := ((p.vertical ho).mpr t).axes.2.1
    apply same_graph (p.solve ho hy hx) (p.sum_exists ho hx nr)
    intro a b u v
    have ar := ((p.vertical ho).mpr u).axes.2.1
    exact (p.add_assoc r pr hb (p.commute ho u) t v (p.plus_zero ar ho')).symm
  · intro w hw z
    have bw : Bit Q e w := .inl hw
    have be : Bit Q e e := .inr rfl
    have wr : Radial Q e w := zero_axis hw
    have ww := p.plus_zero wr hw
    have ew := p.plus_zero er hw
    have we := p.commute hw ew
    obtain ⟨_,ee⟩ := p.sum_exists hw er er
    have a := p.gates r pr bw bw ww (right_zero wr hw) ww z
    have b := p.gates r pr bw be we (p.times_one r wr) we z
    have c := p.gates r pr be bw ew (right_zero er hw) we z
    have d := p.gates r pr be be ee (p.times_one r er) ee z
    exact ⟨a.1,b.1,c.1,d.1,a.2,b.2,c.2,d.2⟩

end PencilMoves

theorem LocalBook.Three.arithmetic (h : LocalBook.Three Q e f i) : ArithmeticLaws Q e f := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  exact p.arithmetic r pr h.no_box h.mul_comm

#print axioms PencilMoves.power_value
#print axioms PencilMoves.arithmetic
#print axioms LocalBook.Three.arithmetic
end Concise.NativeIncidenceDiagram

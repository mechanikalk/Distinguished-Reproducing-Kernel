import FibreMatch

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnFibre
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {D M N : X → X → Prop}


open Release
variable {S : X → Prop} {n l : Nat} {d' u' v' x' y' : X}

/-- Read equality of squared radii directly from a shared diagonal. -/
theorem radius_eq (r : ReturnsAt K e f o) (kx : K x x d) (ky : K y y d)
    (xx : Projective.pairing (Links K) e x x a) (yy : Projective.pairing (Links K) e y y b) :
    a=b := by
  have le := norm_refl r.spine (Range.paired_output r kx)
  exact norm_antisymm r.spine ((Range.diagonal_order r xx yy kx ky).mp le)
    ((Range.diagonal_order r yy xx ky kx).mp le)

/-- The distortion of one exchange depends only on the diagonal
    fibre of its parameter. The next step may use another member. -/
theorem radius_step (r : ReturnsAt K e f o) (ki : K i i d)
    (ii : Projective.pairing (Links K) e i i a)
    (xx : Projective.pairing (Links K) e x x b)
    (step : ∃ t, K t t d ∧ TurnExchange (Links K) e f t x y) :
    ∃ v, Times (Links K) e f a b v ∧ Projective.pairing (Links K) e y y v := by
  obtain ⟨p,_,ab,_⟩ := Release.geometry r
  obtain ⟨t,kt,u,ex,sc⟩ := step
  obtain ⟨j,adj⟩ := adjoint_exists p sc.1
  obtain ⟨w,tw⟩ := p.product adj.radial adj.1
  obtain rfl := radius_eq r ki kt ii (line_pair p adj.radial adj tw)
  have uu := (exchange_pair p ex ex b).mp xx
  obtain ⟨v,prod⟩ := p.product ii.1 xx.1
  obtain ⟨_,tm⟩ := p.product adj.radial uu.1
  have yu := scale_pairing_left p sc uu tm
  obtain ⟨_,bj⟩ := p.product uu.1 adj.1
  obtain ⟨_,_,uy,_⟩ := pair_value p u y
  obtain rfl := adjoint_unique p (pair_hermitian p yu uy)
    (adj.product p (pair_hermitian p uu uu) tm bj)
  exact ⟨v,prod,scale_pairing_left p sc uy (commute_reassociate p tw (ab bj) prod)⟩

/-- Telescoping on any nonempty finite path, represented by induction
    from the target of the first step. If the successive squared radii
    are q₀,...,qₙ, the invariant is q₀ + a·s = s + qₙ with
    s = q₀ + ... + qₙ₋₁. Anisotropy makes s cancellable. -/
theorem telescope (r : ReturnsAt K e f o) (ki : K i i d)
    (ii : Projective.pairing (Links K) e i i a)
    (xx : Projective.pairing (Links K) e x x b) (nx : ¬ Origin (Links K) x)
    (start : ∃ t, K t t d ∧ TurnExchange (Links K) e f t x y)
    (path : ∀ P : X → Prop, P y → (∀ l m, P l →
      (∃ t, K t t d ∧ TurnExchange (Links K) e f t l m) → P m) → P z) :
    let Q := Links K
    ∃ s u w k, SquareValue Q e f s ∧ ¬ Origin Q s ∧ Times Q e f a s u ∧
      Projective.pairing Q e z z w ∧ Plus Q e f b u k ∧ Plus Q e f s w k := by
  intro Q
  obtain ⟨p,anc,_⟩ := Release.geometry r
  have op := Seed.moves p.incidence p.moves
  refine path (fun z => ∃ s u w k, SquareValue Q e f s ∧ ¬ Origin Q s ∧ Times Q e f a s u ∧
      Projective.pairing Q e z z w ∧ Plus Q e f b u k ∧ Plus Q e f s w k) ?_ ?_
  · obtain ⟨v,mul,yy⟩ := radius_step r ki ii xx start
    obtain ⟨k,add⟩ := op.sum_exists p.origin xx.1 yy.1
    refine ⟨b,v,v,k,diagonal_square p anc xx,?_,mul,yy,add,add⟩
    intro zero
    obtain rfl := p.pin zero
    exact nx (diagonal_zero p anc xx)
  rintro l m ⟨s,u,w,k,ss,ns,prod,ll,bu,sw⟩ step
  obtain ⟨v,mul,mm⟩ := radius_step r ki ii ll step
  have ww := diagonal_square p anc ll
  obtain ⟨t,ak⟩ := p.product ii.1 sw.1
  have uv := p.left_dist sw prod mul ak
  obtain ⟨c,kv⟩ := op.sum_exists p.origin sw.1 mm.1
  obtain ⟨_,bt⟩ := op.sum_exists p.origin xx.1 uv.1
  obtain rfl := p.plus_assoc bu uv kv bt
  exact ⟨k,t,v,c,square_sum p anc ss ww sw,norm_sum_live p ss ww ns sw,ak,mm,bt,kv⟩

/-- Returning just one non-origin diagonal value at any positive
    time forces unit distortion. No comparison of a with one and
    no prescribed period, boundedness or completeness is used. -/
theorem return_unit (r : ReturnsAt K e f o) (ki : K i i d)
    (nx : ¬ Origin (Links K) x) (kx : K x x w) (kz : K z z w)
    (start : ∃ t, K t t d ∧ TurnExchange (Links K) e f t x y)
    (path : ∀ P : X → Prop, P y → (∀ l m, P l →
      (∃ t, K t t d ∧ TurnExchange (Links K) e f t l m) → P m) → P z) :
    Projective.pairing (Links K) e i i e := by
  have p := r.spine
  have op := Seed.moves p.incidence p.moves
  obtain ⟨a,_,ii,_⟩ := pair_value p i i
  obtain ⟨b,_,xx,_⟩ := pair_value p x x
  obtain ⟨s,u,v,k,ss,ns,prod,zz,bu,sv⟩ := telescope r ki ii xx nx start path
  obtain rfl := radius_eq r kx kz xx zz
  obtain rfl := op.cancel p.origin bu (op.commute p.origin sv)
  obtain rfl := p.cancel_right ns prod (p.unit_left (norm_square_fixed p ss).1)
  exact ii

#print axioms radius_eq
#print axioms radius_step
#print axioms telescope
#print axioms return_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnFibre

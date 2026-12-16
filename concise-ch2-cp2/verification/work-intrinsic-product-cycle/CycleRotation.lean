import RangeReturn

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release Temperature

open NativeIncidencePlane (Power Numeral)
variable {i j : Nat} {h k l : X}

open NativeIncidencePlane (Grid)

/-- A rotation exchanging the coordinate axes. A pair of rows with
    coordinates (a,b) and (-b,a) witnesses the relation. -/
def Plane (Q : X → X → Prop) (e f o x y : X) : Prop :=
  ∃ a b c, Grid Q e f a b x ∧ Plus Q e f b c o ∧ Grid Q e f c a y

theorem plane_total (p : Spine Q e f o) (x : X) : ∃ u, Plane Q e f o x u := by
  obtain ⟨a,b,gx⟩ := p.cover x
  obtain ⟨c,bc⟩ := (Seed.moves p.incidence p.moves).solve p.origin gx.2.1 (zero_axis p.origin)
  have rc := ((p.incidence.projective_plus p.moves _ _ _).mpr bc).2.1
  obtain ⟨u,gu⟩ := p.incidence.make p.moves rc gx.1
  exact ⟨u,a,b,c,gx,bc,gu⟩

theorem plane_onto (p : Spine Q e f o) (u : X) : ∃ x, Plane Q e f o x u := by
  obtain ⟨c,a,gu⟩ := p.cover u
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨b,cb⟩ := ops.solve p.origin gu.1 (zero_axis p.origin)
  have rb := ((p.incidence.projective_plus p.moves _ _ _).mpr cb).2.1
  obtain ⟨x,gx⟩ := p.incidence.make p.moves gu.2.1 rb
  exact ⟨x,a,b,c,gx,ops.commute p.origin cb,gu⟩

/-- Applying the rotation twice gives exactly the intrinsic half turn. -/
theorem plane_square (p : Spine Q e f o) (x z : X) :
    (∃ y, Plane Q e f o x y ∧ Plane Q e f o y z) ↔ HalfTurn Q x z := by
  apply Iff.trans _ (half_iff p _ _).symm
  constructor
  · rintro ⟨_,⟨_,_,_,gx,bc,gy⟩,⟨_,_,_,gy',ad,gz⟩⟩
    obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gy gy' (fun _ => Iff.rfl)
    exact (p.incidence.intrinsic_sum p.moves _ _ _).mp
      ⟨_,_,_,_,_,_,gx,gz,ad,bc,p.row_zero (zero_axis p.origin)⟩
  intro neg
  obtain ⟨a,b,gx⟩ := p.cover x
  obtain ⟨d,c,gz⟩ := p.cover z
  obtain ⟨ad,bc⟩ := negate_coords p gx gz neg
  obtain ⟨y,gy⟩ := p.incidence.make p.moves gz.2.1 gx.1
  exact ⟨y,⟨a,b,c,gx,bc,gy⟩,c,a,d,gy,ad,gz⟩

theorem plane_fourth (p : Spine Q e f o) (x z : X) :
    (∃ u y v, Plane Q e f o x u ∧ Plane Q e f o u y ∧
      Plane Q e f o y v ∧ Plane Q e f o v z) ↔ SameRow Q x z := by
  have neg (a b : X) := (plane_square p a b).trans (half_iff p a b)
  apply Iff.trans _ (negate_square p x z)
  constructor
  · rintro ⟨u,y,v,xu,uy,yv,vz⟩
    exact ⟨y,(neg x y).mp ⟨u,xu,uy⟩,(neg y z).mp ⟨v,yv,vz⟩⟩
  rintro ⟨y,xy,yz⟩
  obtain ⟨u,xu,uy⟩ := (neg x y).mpr xy
  obtain ⟨v,yv,vz⟩ := (neg y z).mpr yz
  exact ⟨u,y,v,xu,uy,yv,vz⟩

theorem plane_pair (p : Spine Q e f o) (xu : Plane Q e f o x u) (yv : Plane Q e f o y v)
    (z : X) : Projective.pairing Q e x y z ↔ Projective.pairing Q e u v z := by
  obtain ⟨_,_,_,gx,neg,gu⟩ := xu
  obtain ⟨_,_,_,gy,opp,gv⟩ := yv
  obtain ⟨_,ac⟩ := adjoint_exists p gy.1
  obtain ⟨_,ad⟩ := adjoint_exists p gy.2.1
  obtain ⟨_,an⟩ := adjoint_exists p gv.1
  obtain ⟨_,left⟩ := p.product gx.1 ac.1
  obtain ⟨_,right⟩ := p.product gx.2.1 ad.1
  obtain ⟨_,right'⟩ := p.product gu.1 an.1
  obtain rfl := negate_factors p neg opp ad an right right'
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,add⟩ := ops.sum_exists p.origin (product_axis left) (product_axis right)
  have xy := pair_grid p gx gy ac ad left right add
  have uv := pair_grid p gu gv an ac right' left (ops.commute p.origin add)
  exact ⟨fun h => pair_unique p xy h ▸ uv,fun h => pair_unique p uv h ▸ xy⟩

/-- Both comparison paths use the same ordered pairing convention. -/
theorem plane_skew (p : Spine Q e f o) (xu : Plane Q e f o x u) (yv : Plane Q e f o y v)
    (uy : Projective.pairing Q e u y a) (xv : Projective.pairing Q e x v b) :
    Plus Q e f a b o := by
  obtain ⟨w,uw⟩ := plane_total p u
  have wv := (plane_pair p uw yv a).mp uy
  have neg := (half_iff p x w).mp ((plane_square p x w).mp ⟨u,xu,uw⟩)
  obtain ⟨_,add⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin uy.1 xv.1
  exact pair_unique p (add_first p (negate_reverse p neg) wv xv add) (pair_zero_left p v) ▸ add

theorem plane_add (p : Spine Q e f o) (xu : Plane Q e f o x u)
    (yv : Plane Q e f o y v) (zw : Plane Q e f o z w) (sum : IntrinsicSum Q x y z) :
    IntrinsicSum Q u v w := by
  obtain ⟨a,b,c,gx,bc,gu⟩ := xu
  obtain ⟨d,h,k,gy,hk,gv⟩ := yv
  obtain ⟨r,s,t,gz,st,gw⟩ := zw
  obtain ⟨_,probe,path⟩ := sum
  obtain ⟨ad,bh⟩ := p.incidence.sum_coords p.moves probe gx gy gz path
  have op := Seed.moves p.incidence p.moves
  obtain ⟨j,ck⟩ := op.sum_exists p.origin gu.1 gv.1
  have sj := p.plus_medial bh ck bc hk (op.plus_zero (zero_axis p.origin) p.origin)
  obtain rfl := op.cancel p.origin st sj
  exact (p.incidence.intrinsic_sum p.moves _ _ _).mp
    ⟨_,_,_,_,_,_,gu,gv,ck,ad,gw⟩

theorem plane_scale (p : Spine Q e f o) (xu : Plane Q e f o x u)
    (yv : Plane Q e f o y v) (sc : ProjectiveScale Q e t x y) :
    ProjectiveScale Q e t u v := by
  obtain ⟨a,b,c,gx,bc,gu⟩ := xu
  obtain ⟨d,h,k,gy,hk,gv⟩ := yv
  obtain ⟨_,_,ta,tb,gy'⟩ := scaled_axes p gx sc
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gy gy' (fun _ => Iff.rfl)
  obtain ⟨_,tc⟩ := p.product sc.1 gu.1
  have hk' := p.left_dist bc tb tc (p.times_zero_right sc.1)
  obtain rfl := (Seed.moves p.incidence p.moves).cancel p.origin hk hk'
  exact (p.incidence.projective_scale p.moves _ _ _).mpr
    ⟨sc.1,_,_,_,_,gu,tc,ta,gv⟩

theorem plane_bridge (p : Spine Q e f o) : Bridge Q Q (Plane Q e f o) := by
  refine ⟨plane_total p,plane_onto p,?_⟩
  intro x y u v xu yv
  obtain ⟨_,_,val,_⟩ := pair_value p x y
  exact (pair_hit p val).trans (pair_hit p ((plane_pair p xu yv _).mp val)).symm

theorem plane_move (p : Spine Q e f o) : Plane Q e f o e f ∧ ¬ Radial Q e f := by
  have oo := (Seed.moves p.incidence p.moves).plus_zero (zero_axis p.origin) p.origin
  exact ⟨⟨e,o,o,p.row_zero (.inl rfl),oo,p.incidence.mark p.origin⟩,
    fun rf => p.upright ((p.silent rf p.high).symm ▸ p.origin)⟩

/-- The image of the first axis unit is outside the first axis. No
    scalar can give the same image even at this one point. -/
theorem plane_nonscalar (p : Spine Q e f o) : ¬ ∃ t, ProjectiveScale Q e t e f := by
  rintro ⟨t,sc⟩
  exact (plane_move p).2 (product_axis (scaled_value p (.inl rfl) sc))

theorem plane_kernel (law : ReturnsAt K e f o) (xu : Plane (Links K) e f o x u)
    (yv : Plane (Links K) e f o y v) (z : X) : K x y z ↔ K u v z := by
  obtain ⟨p,_,_,ag⟩ := Release.geometry law
  refine (ag _ _ _).trans (Iff.trans ?_ (ag _ _ _).symm)
  exact exists_congr fun _ => and_congr
    (exists_congr fun t => and_congr (plane_pair p xu yv t) Iff.rfl) Iff.rfl

/-- The ordinary plane rotation needs only the two recovered axes.
    It is a total linear operator on rows with exact kernel invariance. -/
theorem plane_operator (law : ReturnsAt K e f o) :
    let Q := Links K
    let A := Plane Q e f o
    Bridge Q Q A ∧ A e f ∧ (¬ Radial Q e f) ∧ (¬ ∃ t, ProjectiveScale Q e t e f) ∧
    (∀ x z, (∃ y, A x y ∧ A y z) ↔ HalfTurn Q x z) ∧
    (∀ x z, (∃ u y v, A x u ∧ A u y ∧ A y v ∧ A v z) ↔ SameRow Q x z) ∧
    (∀ x y z u v w, A x u → A y v → A z w → IntrinsicSum Q x y z → IntrinsicSum Q u v w) ∧
    (∀ x y u v t, A x u → A y v → ProjectiveScale Q e t x y → ProjectiveScale Q e t u v) ∧
    (∀ x y u v a b, A x u → A y v → Projective.pairing Q e u y a →
      Projective.pairing Q e x v b → Plus Q e f a b o) ∧
    (∀ x y u v t, A x u → A y v → (Projective.pairing Q e x y t ↔ Projective.pairing Q e u v t)) ∧
    ∀ x y u v t, A x u → A y v → (K x y t ↔ K u v t) := by
  intro Q A
  have p := (Release.geometry law).1
  exact ⟨plane_bridge p,(plane_move p).1,(plane_move p).2,plane_nonscalar p,
    plane_square p,plane_fourth p,fun _ _ _ _ _ _ => plane_add p,fun _ _ _ _ _ => plane_scale p,
    fun _ _ _ _ _ _ => plane_skew p,fun _ _ _ _ t xu yv => plane_pair p xu yv t,
    fun _ _ _ _ t xu yv => plane_kernel law xu yv t⟩

#print axioms Plane
#print axioms plane_total
#print axioms plane_onto
#print axioms plane_square
#print axioms plane_fourth
#print axioms plane_pair
#print axioms plane_skew
#print axioms plane_add
#print axioms plane_scale
#print axioms plane_bridge
#print axioms plane_move
#print axioms plane_nonscalar
#print axioms plane_kernel
#print axioms plane_operator
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle

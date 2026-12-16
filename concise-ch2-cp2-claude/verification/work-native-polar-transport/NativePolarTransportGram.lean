import NativePolarTransportMetric

/-! Read both ordered ratios as areas. Reversal of the two inputs
reverses the product in each adjoint. Both ratios use the same
right denominator, so the factors need never be interchanged. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed Generation AreaLaw
open NativeIncidenceDiagram (Area)
open NativeIncidencePlane (Origin Grid Plus Times Difference)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop} {e f o x y z a b c d u v r t q l : X} {s : Bool}
variable (p : Spine Q e f o)
include p

theorem pair_hermitian (xy : Projective.pairing Q e x y u) (yx : Projective.pairing Q e y x v) :
    Adjoint Q e f u v := by
  obtain ⟨_,_,g⟩ := p.cover x
  obtain ⟨_,_,j⟩ := p.cover y
  obtain ⟨_,ca⟩ := adjoint_exists p g.1
  obtain ⟨_,cb⟩ := adjoint_exists p g.2.1
  obtain ⟨_,cc⟩ := adjoint_exists p j.1
  obtain ⟨_,cd⟩ := adjoint_exists p j.2.1
  obtain ⟨_,m⟩ := p.product g.1 cc.1
  obtain ⟨_,n⟩ := p.product g.2.1 cd.1
  obtain ⟨_,m'⟩ := p.product j.1 ca.1
  obtain ⟨_,n'⟩ := p.product j.2.1 cb.1
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,h⟩ := ops.sum_exists p.origin (product_axis m) (product_axis n)
  obtain ⟨_,k⟩ := ops.sum_exists p.origin (product_axis m') (product_axis n')
  obtain rfl := pair_unique p xy (pair_grid p g j cc cd m n h)
  obtain rfl := pair_unique p yx (pair_grid p j g ca cb m' n' k)
  exact (ca.product p (cc.reverse p) m m').add p (cb.product p (cd.reverse p) n n') h k

theorem form_hermitian (xy : Projective.form Q e s x y u) (yx : Projective.form Q e s y x v) :
    Adjoint Q e f u v := by
  obtain ⟨_,h,m⟩ := xy
  obtain ⟨_,j,n⟩ := yx
  have c := pair_hermitian p h j
  have add := p.incidence.projective_plus p.moves
  cases s
  · change Projective.plus Q e _ u e at m
    change Projective.plus Q e _ v e at n
    obtain ⟨_,b⟩ := adjoint_exists p m.2.1
    have ops := Seed.moves p.incidence p.moves
    obtain ⟨_,k⟩ := ops.sum_exists p.origin j.1 b.1
    obtain rfl := adjoint_unique p (c.add p b ((add _ _ _).mp m) k) (adjoint_unit p)
    exact ops.cancel p.origin k ((add _ _ _).mp n) ▸ b
  · exact (adjoint_unit p).add p c ((add _ _ _).mp m) ((add _ _ _).mp n)

theorem area_by_columns (gu : Grid Q e f a b u) (gv : Grid Q e f c d v)
    (left : Times Q e f a d r) (right : Times Q e f b c t) (z : X) :
    Area Q e f u v z ↔ Difference Q e f r t z := by
  refine ⟨?_,fun sub => ⟨_,_,_,_,_,_,gu,gv,left,right,sub⟩⟩
  rintro ⟨_,_,_,_,_,_,hu,hv,l,k,sub⟩
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gu hu (fun _ => Iff.rfl)
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gv hv (fun _ => Iff.rfl)
  obtain rfl := p.incidence.rays.single left l
  obtain rfl := p.incidence.rays.single right k
  exact sub

theorem area_product_iff (x y z : X) : AreaProduct Q e f x y z ↔ Times Q e f x y z := by
  have ops := Seed.moves p.incidence p.moves
  have zero := p.times_zero_left (zero_axis p.origin)
  constructor
  · rintro ⟨_,_,_,ho,gu,gv,ar⟩
    obtain rfl := p.pin ho
    obtain ⟨_,mul⟩ := p.product gu.1 gv.2.1
    have sub := (area_by_columns p gu gv mul zero z).mp ar
    exact ops.cancel p.origin (ops.commute p.origin (ops.plus_zero (product_axis mul) p.origin)) sub ▸ mul
  · intro mul
    obtain ⟨rx,ry⟩ := product_axes mul
    obtain ⟨_,gv⟩ := p.incidence.make p.moves (zero_axis p.origin) ry
    exact ⟨_,_,_,p.origin,p.row_zero rx,gv,(area_by_columns p (p.row_zero rx) gv mul zero z).mpr
      (ops.commute p.origin (ops.plus_zero (product_axis mul) p.origin))⟩

theorem area_complement (td : Times Q e f t d c) (qd : Times Q e f q d l) (nd : ¬ Origin Q d) :
    Difference Q e f d c l ↔ Plus Q e f t q e := by
  have ops := Seed.moves p.incidence p.moves
  have one := p.unit_left (product_axes td).2
  refine ⟨?_,fun sum => p.right_dist sum td qd one⟩
  intro sub
  obtain ⟨_,add⟩ := ops.sum_exists p.origin (product_axes td).1 (product_axes qd).1
  obtain ⟨_,mul⟩ := p.product add.1 (product_axes td).2
  obtain rfl := ops.single p.origin (p.right_dist add td qd mul) sub
  exact p.cancel_right nd mul one ▸ add

theorem direct_gram (a : Anchor Q e) (s : Bool) (x y q t : X) :
    AreaLaw.GramAreas Q e f s x y q t ↔ Projective.metric Q e s x y q t := by
  have add := p.incidence.projective_plus p.moves
  have mul := p.incidence.projective_times p.moves
  have ar := area_product_iff p
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,xx,yy,xy,yx,g,j,diag,nd,cross,area,dq,dt⟩
    have uv := (ar _ _ _).mp diag
    have ab := (ar _ _ _).mp cross
    have td := (ar _ _ _).mp dt
    have sub := (area_by_columns p g j uv ab _).mp area
    have sum := (area_complement p td ((ar _ _ _).mp dq) nd).mp sub
    obtain ⟨_,_,_,inv,_,_⟩ := p.two_sided_inverse (product_axis uv) nd
    exact ⟨_,⟨_,xx,_,yy,(mul _ _ _).mpr uv⟩,_,(mul _ _ _).mpr inv,_,xy,_,
      (projective_star_iff p).mpr (adjoint_conjugate p a (form_hermitian p xy yx)),
      _,(mul _ _ _).mpr ab,(mul _ _ _).mpr (p.inverse_undo_right inv td),(add _ _ _).mpr sum⟩
  · rintro ⟨d,⟨_,xx,_,yy,uv⟩,_,inv,_,xy,_,conj,_,ab,cr,sum⟩
    obtain ⟨_,_,yx,_⟩ := form_value p s y x
    have cj := (conjugate_iff p a).mp ((projective_star_iff p).mp conj)
    obtain rfl := adjoint_unique p cj (form_hermitian p xy yx)
    have ir := (mul _ _ _).mp inv
    have rd := (product_axes ir).1
    have nd : ¬ Origin Q d := by
      intro hz
      obtain rfl := p.pin hz
      exact p.unit ((p.incidence.rays.single ir (p.times_zero_left (product_axes ir).2)).symm ▸ p.origin)
    obtain ⟨_,_,_,_,ri,one⟩ := p.two_sided_inverse rd nd
    obtain rfl := one _ (.inl ir)
    have td := p.inverse_undo_right ri ((mul _ _ _).mp cr)
    obtain ⟨_,qd⟩ := p.product sum.2.1 rd
    obtain ⟨_,g⟩ := p.incidence.make p.moves uv.1 ab.1
    obtain ⟨_,j⟩ := p.incidence.make p.moves ab.2.1 uv.2.1
    have diag := (mul _ _ _).mp uv
    have cross := (mul _ _ _).mp ab
    have sub := (area_complement p td qd nd).mpr ((add _ _ _).mp sum)
    exact ⟨_,_,_,_,_,_,_,_,_,xx,yy,xy,yx,g,j,(ar _ _ _).mpr diag,nd,(ar _ _ _).mpr cross,
      (area_by_columns p g j diag cross _).mpr sub,(ar _ _ _).mpr qd,(ar _ _ _).mpr td⟩

#print axioms pair_hermitian
#print axioms form_hermitian
#print axioms area_by_columns
#print axioms area_product_iff
#print axioms area_complement
#print axioms direct_gram
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar

import AlignBase

/- Lift a relation on sampled endpoints to fractions. A polar neighbour
   uses the opposite unit as numerator and the conjugate as denominator. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Plus Times Conjugate Opposite Pairing)
open PencilMoves (product_axis cancel_factor)

variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x y z : X} {l m j' p q t' : Y}

def AxisFraction (Q : X → X → Prop) (e f : X) (R : Y → Y → Prop) (l m : Y)
    (D : X → Y → Prop) (x : X) (p : Y) :=
  ∃ a b u v, D a b ∧ D u v ∧ ¬ Origin Q a ∧ ¬ Origin R b ∧
    Times Q e f a x u ∧ Times R l m b p v

variable (h : Three Q e f i) (k : Three R l m j')
variable {D : X → Y → Prop}
variable (shared : ∀ {x p}, SharedEndpoint Q e f i R l m j' x p → D x p)
variable (zero : ∀ {x p}, D x p → (Origin Q x ↔ Origin R p))
variable (add : ∀ {x y z p q t}, D x p → D y q → Plus Q e f x y z → Plus R l m p q t → D z t)
variable (mul : ∀ {x y z p q t}, D x p → D y q → Times Q e f x y z → Times R l m p q t → D z t)
variable (star : ∀ {x y p q}, D x p → Conjugate Q e f x y → Conjugate R l m p q → D y q)

namespace AxisFraction
include h

theorem scale_zero (n : ¬ Origin Q x) (g : Times Q e f x y z) : Origin Q y ↔ Origin Q z := by
  have b := Basis.basic_of_three h
  obtain ⟨_,u,r,s,_⟩ := h.ground
  have ray := u.full_rays r s
  have rx := (product_axes g).1
  exact ⟨fun o => ray.single (b.times_zero rx o) g ▸ o,
    fun o => cancel_factor ray n (b.times_zero rx o) g ▸ o⟩

theorem conj_live (cx : Conjugate Q e f x y) (nx : ¬ Origin Q x) : ¬ Origin Q y := by
  obtain ⟨g,_,_,send⟩ := h.ground.2.moves.conj_map h.ground.2.reflection
  exact fun o => nx ((g.origin x).mpr ((send cx).symm ▸ o))

theorem edge_zero (pair : Pairing Q e f x y z) {u : X} (sum : Plus Q e f e z u) :
    Q x y ↔ Origin Q u := by
  apply (h.edge_pairing pair).trans
  refine ⟨?_,fun o => ⟨_,o,sum⟩⟩
  rintro ⟨_,o,g⟩
  exact h.ground.2.moves.single o g sum ▸ o

include k

include zero in
theorem origin (g : AxisFraction Q e f R l m D x p) : Origin Q x ↔ Origin R p := by
  obtain ⟨_,_,_,_,_,d,n,t,a,b⟩ := g
  exact (scale_zero h n a).trans ((zero d).trans (scale_zero k t b).symm)

include shared in
theorem common (g : Profile.Common Q e f i R l m j' x p) : D x p := by
  obtain ⟨code,hx,hp⟩ := (common_iff_code h k).mp g
  exact shared ⟨fun _ => code,
    fun _ _ => ⟨0,fun _ _ _ m => .inl (h.code_unique m hx)⟩,
    fun _ _ => ⟨0,fun _ _ _ m => .inl (k.code_unique m hp)⟩,
    .inl ⟨fun n _ _ _ _ => h.self_near code n,fun _ => x,fun _ => hx⟩⟩

include shared star in
theorem endpoint (g : EndpointAxis Q e f i R l m j' x p)
    (cx : Conjugate Q e f x y) (cp : Conjugate R l m p q) :
    AxisFraction Q e f R l m D x p ∧ AxisFraction Q e f R l m D y q := by
  obtain ⟨_,u,r,_,_⟩ := h.ground
  obtain ⟨_,v,s,_,_⟩ := k.ground
  have neg {a b} (oa : Opposite Q e f e a) (ob : Opposite R l m l b) : D a b := by
    have g := Profile.Common.of_draw h k (x:=a) (p:=b) (t:=.neg .one)
      ⟨e,rfl,oa⟩ ⟨l,rfl,ob⟩
    exact common h k shared g
  rcases g with g | ⟨a,b,ab,rx,rp,ax,bp⟩
  · have one := common h k shared (Profile.Common.unit h k)
    have unit {a b} (d : D a b) (ra : Radial Q e a) (rb : Radial R l b) :
        AxisFraction Q e f R l m D a b :=
      ⟨e,l,a,b,one,d,u.unit_from_reflection r,v.unit_from_reflection s,u.one_times ra,v.one_times rb⟩
    exact ⟨unit (shared g) cx.1 cp.1,unit (star (shared g) cx cp) cx.2.1 cp.2.1⟩
  have dab := shared ab
  obtain ⟨_,la,lb,_⟩ := ab
  have ra := endpoint_radial h la
  have rb := endpoint_radial k lb
  have na : ¬ Origin Q a := fun o => o x ax
  have nb : ¬ Origin R b := fun o => o p bp
  obtain ⟨_,ca⟩ := u.conjugate_exists r ra
  obtain ⟨_,cb⟩ := v.conjugate_exists s rb
  obtain ⟨_,xa,oa⟩ := (ca.2.2 x rx).mp ((h.symmetric a x).mp ax)
  obtain ⟨_,pb,ob⟩ := (cb.2.2 p rp).mp ((k.symmetric b p).mp bp)
  obtain ⟨_,ay,oy⟩ := (cx.2.2 a ra).mp ax
  obtain ⟨_,bq,oq⟩ := (cp.2.2 b rb).mp bp
  exact ⟨⟨_,_,_,_,star dab ca cb,neg oa ob,conj_live h ca na,conj_live k cb nb,
      (Basis.basic_of_three h).drawing_comm xa,(Basis.basic_of_three k).drawing_comm pb⟩,
    ⟨_,_,_,_,dab,neg oy oq,na,nb,ay,bq⟩⟩

include mul

theorem times (a : AxisFraction Q e f R l m D x p) (b : AxisFraction Q e f R l m D y q)
    (xy : Times Q e f x y z) (pq : Times R l m p q t') : AxisFraction Q e f R l m D z t' := by
  obtain ⟨_,u,r,s,_⟩ := h.ground
  obtain ⟨_,v,w,t,_⟩ := k.ground
  obtain ⟨_,_,_,_,da,du,na,na',ax,ap⟩ := a
  obtain ⟨_,_,_,_,db,dv,nb,nb',by',bq⟩ := b
  obtain ⟨_,ab⟩ := u.product_exists r s (product_axes ax).1 (product_axes by').1
  obtain ⟨_,ab'⟩ := v.product_exists w t (product_axes ap).1 (product_axes bq).1
  obtain ⟨_,uv⟩ := u.product_exists r s (product_axis ax) (product_axis by')
  obtain ⟨_,uv'⟩ := v.product_exists w t (product_axis ap) (product_axis bq)
  exact ⟨_,_,_,_,mul da db ab ab',mul du dv uv uv',
    (u.product_nonzero r s ab).mpr ⟨na,nb⟩,(v.product_nonzero w t ab').mpr ⟨na',nb'⟩,
    (Basis.basic_of_three h).clear_product ax by' xy ab uv,
    (Basis.basic_of_three k).clear_product ap bq pq ab' uv'⟩

include add in
theorem plus (a : AxisFraction Q e f R l m D x p) (b : AxisFraction Q e f R l m D y q)
    (xy : Plus Q e f x y z) (pq : Plus R l m p q t') : AxisFraction Q e f R l m D z t' := by
  obtain ⟨_,u,r,s,_⟩ := h.ground
  obtain ⟨_,v,w,t,_⟩ := k.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,hl⟩ := w.origin
  obtain ⟨_,_,_,_,da,du,na,na',ax,ap⟩ := a
  obtain ⟨_,_,_,_,db,dv,nb,nb',by',bq⟩ := b
  obtain ⟨_,ab⟩ := u.product_exists r s (product_axes ax).1 (product_axes by').1
  obtain ⟨_,ab'⟩ := v.product_exists w t (product_axes ap).1 (product_axes bq).1
  obtain ⟨_,bu⟩ := u.product_exists r s (product_axes by').1 (product_axis ax)
  obtain ⟨_,bu'⟩ := v.product_exists w t (product_axes bq).1 (product_axis ap)
  obtain ⟨_,av⟩ := u.product_exists r s (product_axes ax).1 (product_axis by')
  obtain ⟨_,av'⟩ := v.product_exists w t (product_axes ap).1 (product_axis bq)
  obtain ⟨_,sum⟩ := u.sum_exists ho (product_axis bu) (product_axis av)
  obtain ⟨_,sum'⟩ := v.sum_exists hl (product_axis bu') (product_axis av')
  exact ⟨_,_,_,_,mul da db ab ab',add (mul db du bu bu') (mul da dv av av') sum sum',
    (u.product_nonzero r s ab).mpr ⟨na,nb⟩,(v.product_nonzero w t ab').mpr ⟨na',nb'⟩,
    (Basis.basic_of_three h).clear_sum ax by' xy ab bu av sum,
    (Basis.basic_of_three k).clear_sum ap bq pq ab' bu' av' sum'⟩

end AxisFraction

/-- Incidence is the vanishing of one plus the Hermitian pairing.
    A relation on shared endpoints suffices even if it omits their inverses. -/
theorem fractions_incidence (h : Three Q e f i) (k : Three R l m j') (D : X → Y → Prop)
    (shared : ∀ {x p}, SharedEndpoint Q e f i R l m j' x p → D x p)
    (zero : ∀ {x p}, D x p → (Origin Q x ↔ Origin R p))
    (add : ∀ {x y z p q t}, D x p → D y q → Plus Q e f x y z → Plus R l m p q t → D z t)
    (mul : ∀ {x y z p q t}, D x p → D y q → Times Q e f x y z → Times R l m p q t → D z t)
    (star : ∀ {x y p q}, D x p → Conjugate Q e f x y → Conjugate R l m p q → D y q) :
    EndpointIncidence Q e f i R l m j' := by
  obtain ⟨_,u,r,s,_⟩ := h.ground
  obtain ⟨_,v,w,t,_⟩ := k.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,hl⟩ := w.origin
  have unit := (AxisFraction.endpoint h k shared star
    (endpoint_of_common h k (Profile.Common.unit h k)) (u.conj_unit r) (v.conj_unit w)).1
  rintro x y p q ⟨_,_,_,_,gx,gp,a,b⟩ ⟨_,_,_,_,gy,gq,c,d⟩
  obtain ⟨_,ca⟩ := u.conjugate_exists r gx.1
  obtain ⟨_,ca'⟩ := v.conjugate_exists w gp.1
  obtain ⟨_,cb⟩ := u.conjugate_exists r gx.2.1
  obtain ⟨_,cb'⟩ := v.conjugate_exists w gp.2.1
  obtain ⟨_,cc⟩ := u.conjugate_exists r gy.1
  obtain ⟨_,cc'⟩ := v.conjugate_exists w gq.1
  obtain ⟨_,cd⟩ := u.conjugate_exists r gy.2.1
  obtain ⟨_,cd'⟩ := v.conjugate_exists w gq.2.1
  obtain ⟨_,ac⟩ := u.product_exists r s gx.1 cc.2.1
  obtain ⟨_,ac'⟩ := v.product_exists w t gp.1 cc'.2.1
  obtain ⟨_,bd⟩ := u.product_exists r s gx.2.1 cd.2.1
  obtain ⟨_,bd'⟩ := v.product_exists w t gp.2.1 cd'.2.1
  obtain ⟨_,z⟩ := u.sum_exists ho (product_axis ac) (product_axis bd)
  obtain ⟨_,z'⟩ := v.sum_exists hl (product_axis ac') (product_axis bd')
  obtain ⟨_,sum⟩ := u.sum_exists ho (.inl rfl) z.1
  obtain ⟨_,sum'⟩ := v.sum_exists hl (.inl rfl) z'.1
  have left := AxisFraction.times h k mul (AxisFraction.endpoint h k shared star a ca ca').1
    (AxisFraction.endpoint h k shared star c cc cc').2 ac ac'
  have right := AxisFraction.times h k mul (AxisFraction.endpoint h k shared star b cb cb').1
    (AxisFraction.endpoint h k shared star d cd cd').2 bd bd'
  have value := AxisFraction.plus h k add mul left right z z'
  have test := AxisFraction.origin h k zero (AxisFraction.plus h k add mul unit value sum sum')
  exact (AxisFraction.edge_zero h ⟨_,_,_,_,_,_,_,_,gx,gy,cc,cd,ac,bd,z⟩ sum).trans
    (test.trans (AxisFraction.edge_zero k ⟨_,_,_,_,_,_,_,_,gp,gq,cc',cd',ac',bd',z'⟩ sum').symm)

#print axioms AxisFraction
#print axioms AxisFraction.scale_zero
#print axioms AxisFraction.conj_live
#print axioms AxisFraction.edge_zero
#print axioms AxisFraction.origin
#print axioms AxisFraction.common
#print axioms AxisFraction.endpoint
#print axioms AxisFraction.times
#print axioms AxisFraction.plus
#print axioms fractions_incidence
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

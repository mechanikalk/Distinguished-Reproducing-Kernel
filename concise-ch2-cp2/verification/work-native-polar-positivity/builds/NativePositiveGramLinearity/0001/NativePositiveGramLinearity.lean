import NativePolarLawSolution

/-! Addition and scaling in the first slot of the pairing.
Each operation is witnessed locally on its diagram. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram.PencilMoves
open NativeIncidencePlane (Origin Radial Grid AddPoint Pairing Plus Times)
variable {X : Type} {Q : X → X → Prop} {e f i a b c d x y z t k u v w : X}
variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)
    (hb : ¬ Box Q)

theorem gram_axis (g : Pairing Q e f x y z) : Radial Q e z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,s⟩ := g
  exact s.1

include p r pr hb

private theorem interchange (ab : Plus Q e f a b u) (cd : Plus Q e f c d v)
    (ac : Plus Q e f a c x) (bd : Plus Q e f b d y) (total : Plus Q e f x y t) :
    Plus Q e f u v t := by
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,by'⟩ := p.sum_exists ho ((p.vertical ho).mpr ac).axes.2.1 bd.1
  have first := p.regroup r pr hb ac by' total
  have mid := p.regroup r pr hb (p.commute ho bd) (p.commute ho cd) (p.commute ho by')
  obtain ⟨_,uv⟩ := p.sum_exists ho ab.1 cd.1
  exact p.add_assoc r pr hb ab mid uv first ▸ uv

theorem gram_add (g : AddPoint Q e f x y z) (gx : Pairing Q e f x k u)
    (gy : Pairing Q e f y k v) (gz : Pairing Q e f z k w) :
    Plus Q e f u v w := by
  obtain ⟨_,_,_,_,_,_,hx,hy,ma,mb,hz⟩ := g
  obtain ⟨_,_,_,_,_,_,_,_,ax,bx,cx,dx,ux,vx,sx⟩ := gx
  obtain ⟨_,_,_,_,_,_,_,_,ay,by',cy,dy,uy,vy,sy⟩ := gy
  obtain ⟨_,_,_,_,_,_,_,_,az,bz,cz,dz,uz,vz,sz⟩ := gz
  obtain ⟨rfl,rfl⟩ := p.point_labels r hx ax
  obtain ⟨rfl,rfl⟩ := p.point_labels r hy ay
  obtain ⟨rfl,rfl⟩ := p.point_labels r hz az
  obtain ⟨rfl,rfl⟩ := p.point_labels r bx by'
  obtain ⟨rfl,rfl⟩ := p.point_labels r bx bz
  obtain rfl := r.functional p.grid r.origin p.make cx cy
  obtain rfl := r.functional p.grid r.origin p.make cx cz
  obtain rfl := r.functional p.grid r.origin p.make dx dy
  obtain rfl := r.functional p.grid r.origin p.make dx dz
  exact p.interchange r pr hb sx sy (p.right_dist r pr hb ma ux uy uz)
    (p.right_dist r pr hb mb vx vy vz) sz

omit hb in
theorem gram_multiple (ht : Radial Q e t) (x : X) : ∃ y, Scale Q e f t x y := by
  obtain ⟨_,_,hx⟩ := p.grid.cover x
  obtain ⟨_,u⟩ := p.product_exists r pr ht hx.1
  obtain ⟨_,v⟩ := p.product_exists r pr ht hx.2.1
  obtain ⟨y,hy⟩ := p.make _ _ (product_axis u) (product_axis v)
  exact ⟨y,ht,_,_,_,_,hx,u,v,hy⟩

theorem gram_scale (g : Scale Q e f t x y) (gx : Pairing Q e f x k u)
    (gy : Pairing Q e f y k v) : Times Q e f t u v := by
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨rt,_,_,_,_,hx,ma,mb,hy⟩ := g
  obtain ⟨_,_,_,_,_,_,_,_,ax,bx,cx,dx,ux,vx,sx⟩ := gx
  obtain ⟨_,_,_,_,_,_,_,_,ay,by',cy,dy,uy,vy,sy⟩ := gy
  obtain ⟨rfl,rfl⟩ := p.point_labels r hx ax
  obtain ⟨rfl,rfl⟩ := p.point_labels r hy ay
  obtain ⟨rfl,rfl⟩ := p.point_labels r bx by'
  obtain rfl := r.functional p.grid r.origin p.make cx cy
  obtain rfl := r.functional p.grid r.origin p.make dx dy
  obtain ⟨_,mu⟩ := p.product_exists r pr rt (product_axis ux)
  obtain ⟨_,mv⟩ := p.product_exists r pr rt (product_axis vx)
  obtain ⟨_,mw⟩ := p.product_exists r pr rt sx.1
  have tu := (p.mul_assoc r pr hb ma ux uy mu).symm ▸ mu
  have tv := (p.mul_assoc r pr hb mb vx vy mv).symm ▸ mv
  exact p.single ho (p.left_dist r pr hb sx tu tv mw) sy ▸ mw

/-- If x = t·y + z and the lifted readings against k have ratio t,
the residual pairs with k to t−1. -/
theorem gram_residual (m : Scale Q e f t y v) (a : AddPoint Q e f v z x)
    (one : Plus Q e f e w t) (sx : SignedForm Q e f true x k b)
    (sy : SignedForm Q e f true y k c) (ratio : Times Q e f t c b) :
    Pairing Q e f z k w := by
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,gx,qx⟩ := sx
  obtain ⟨_,gy,qy⟩ := sy
  obtain ⟨_,gv⟩ := p.pairing_exists r pr v k
  obtain ⟨_,gz⟩ := p.pairing_exists r pr z k
  have sv := p.gram_scale r pr hb m gy gv
  have ax := p.gram_add r pr hb a gv gz gx
  have qv := p.left_dist r pr hb qy (p.times_one r m.1) sv ratio
  obtain ⟨_,aw⟩ := p.sum_exists ho ((p.vertical ho).mpr one).axes.2.1 (gram_axis gv)
  have sum := p.regroup r pr hb one aw qv
  exact p.cancel ho ax (p.cancel ho sum qx ▸ p.commute ho aw) ▸ gz

#print axioms gram_axis
#print axioms interchange
#print axioms gram_add
#print axioms gram_multiple
#print axioms gram_scale
#print axioms gram_residual
end Concise.NativeIncidenceDiagram.PencilMoves

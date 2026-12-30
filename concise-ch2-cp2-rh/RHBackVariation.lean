import RHResponseLinear

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- First coefficient of B(x + t u,y) applied to a fixed vector v.
    Differentiate the outside scalar and the tilted column separately. -/
def BackVariation (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u v c : X) :=
  ∃ d p a b k, hs_pair Q e o sign e x e y d ∧ Tilt Q e o sign x y v p ∧
    SignedProbe Q e o sign y u a ∧ SignedProbe Q e o sign y v b ∧
    am_mul Q e o d b k ∧ FrameSum Q e o p u a k c

theorem variation_total (w : rw_marked Q e o f M D P) (sign : Bool) (x y u v : X) :
    ∃ c, BackVariation Q e o sign x y u v c := by
  obtain ⟨d,h⟩ := hs_total w sign am_unit am_unit x y
  obtain ⟨p,g⟩ := tilt_total w sign x y v
  obtain ⟨a,ua⟩ := signed_total w sign y u
  obtain ⟨b,vb⟩ := signed_total w sign y v
  obtain ⟨k,db,_⟩ := am_total w (hs_axis w h) b
  obtain ⟨c,t⟩ := frame_sum_total w (signed_axis w ua) (am_closed w db (signed_axis w vb)) p u
  exact ⟨c,d,p,a,b,k,h,g,ua,vb,db,t⟩

theorem tilt_increment (w : rw_marked Q e o f M D P)
    (xu : IntrinsicSum Q x u z) (h : Tilt Q e o sign x y v p)
    (vb : SignedProbe Q e o sign y v b) (bu : am_mul Q e o b u t)
    (pt : IntrinsicSum Q p t q) : Tilt Q e o sign z y v q := by
  obtain ⟨_,i,r,ax,vi⟩ := h
  obtain ⟨k,bz,_⟩ := am_total w (ad_axis w bu) z
  have ik := ag_distrib w xu (am_move w ax (signed_unique w r vb) am_refl am_refl) bu bz
  exact ⟨b,k,vb,bz,az_rotate w vi ik pt⟩

/-- The whole finite increment is the first coefficient plus exactly
    φ(u) φ(v) u. This identity includes both singular endpoints. -/
theorem variation_remainder (w : rw_marked Q e o f M D P)
    (xu : IntrinsicSum Q x u z) (initial : ChartBack Q e o sign x y v i)
    (change : BackVariation Q e o sign x y u v c)
    (pu : SignedProbe Q e o sign y u a) (pv : SignedProbe Q e o sign y v b)
    (bu : am_mul Q e o b u t) (at' : am_mul Q e o a t s)
    (ic : IntrinsicSum Q i c l) (next : ChartBack Q e o sign z y v j) :
    IntrinsicSum Q l s j := by
  obtain ⟨d,p,_,_,_,base,h,ua,vb,db,_,_,ap,ku,sum⟩ := change
  obtain ⟨_,_,first,t0,m0⟩ := initial
  obtain ⟨n,_,last,t1,m1⟩ := next
  obtain ⟨q,pt⟩ := (an_group w).reversible.toProbeSum.total p t
  have endTilt := tilt_increment w xu h pv bu pt
  have dp := am_move w m0 (hs_unique w first base) (tilt_unique w t0 h) am_refl
  have nq := am_move w m1 am_refl (tilt_unique w t1 endTilt) am_refl
  obtain ⟨_,dt,_⟩ := am_total w (hs_axis w base) t
  have db' := am_move w db am_refl (signed_unique w vb pv) am_refl
  have dt' := am_move w dt am_refl am_refl (am_rev (am_assoc w db' bu ku dt))
  exact az_expand w (chart_base_sum w base pu xu last) pt nq dp dt'
    (am_move w ap (signed_unique w ua pu) am_refl am_refl) at' (an_swap w sum) ic

/-- C is the negative of the connection matrix in the convention
    G = B⁻¹, so C(u)v = (∂ᵤB)(Gv). -/
def ConnectionRead (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u v c : X) :=
  ∃ p, FirstResponse Q e o sign x y v p ∧ BackVariation Q e o sign x y u p c

theorem connection_total (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (nd : ¬ SameRow Q d o) (u v : X) :
    ∃ c, ConnectionRead Q e o sign x y u v c := by
  obtain ⟨p,g⟩ := metric_solve w base nd v
  obtain ⟨c,k⟩ := variation_total w sign x y u p
  exact ⟨c,p,(response_iff w).mpr g,k⟩

theorem connection_cleared (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (h : ConnectionRead Q e o sign x y u v c)
    (pu : SignedProbe Q e o sign y u a) (pv : SignedProbe Q e o sign y v b)
    (dc : am_mul Q e o d c t) : FrameSum Q e o v u a b t := by
  obtain ⟨g,hg,_,p,_,_,k,other,hp,ua,gb,dk,_,l,ap,ku,sum⟩ := h
  obtain ⟨_,_,_,prior,pg,prod⟩ := (response_iff w).mp hg
  have dp := am_move w prod (hs_unique w prior base) (tilt_unique w pg hp) am_refl
  have dk' := am_move w dk (hs_unique w other base) am_refl am_refl
  obtain ⟨_,db,_⟩ := am_total w (hs_axis w base) k
  have kb := signed_unique w (signed_scale w (tilt_read w base hp gb dk') dp db) pv
  obtain ⟨_,av,_⟩ := am_total w (signed_axis w pu) v
  obtain ⟨_,lu,_⟩ := am_total w (hs_axis w base) l
  exact ⟨_,_,av,am_move w (am_compose w db ku lu) kb am_refl am_refl,
    ag_distrib w sum (scalar_swap w dp (am_move w ap (signed_unique w ua pu) am_refl am_refl) av) lu dc⟩

#print axioms BackVariation
#print axioms variation_total
#print axioms tilt_increment
#print axioms variation_remainder
#print axioms ConnectionRead
#print axioms connection_total
#print axioms connection_cleared
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

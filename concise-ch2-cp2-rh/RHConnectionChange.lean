import RHBackVariation
import RHPlaneTrace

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

theorem signed_second_sum (w : rw_marked Q e o f M D P)
    (p : SignedProbe Q e o sign y u a) (q : SignedProbe Q e o sign j u b)
    (yj : IntrinsicSum Q y j z) (ab : IntrinsicSum Q a b c) :
    SignedProbe Q e o sign z u c := by
  obtain ⟨_,r,s⟩ := p
  obtain ⟨_,t,g⟩ := q
  obtain ⟨_,ik,h⟩ := hp_sign_sum w (hs_reverse_sign w s) (hs_reverse_sign w g) ab
  exact ⟨_,ah_add_right w r t yj ik,h⟩

theorem second_base_sum (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (h : SignedProbe Q e o sign j x b)
    (yj : IntrinsicSum Q y j z) (next : hs_pair Q e o sign e x e z n) :
    IntrinsicSum Q d b n := by
  obtain ⟨a,g⟩ := signed_total w sign y x
  obtain ⟨_,s⟩ := (an_group w).reversible.toProbeSum.total a b
  exact defect_assoc w (signed_base w base g) s
    (signed_base w next (signed_second_sum w g h yj s))

theorem connection_divide (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (nd : ¬ SameRow Q d o)
    (h : ConnectionRead Q e o sign x y u v c) (pu : SignedProbe Q e o sign y u a)
    (pv : SignedProbe Q e o sign y v b) (id' : am_mul Q e o i d a)
    (kd : am_mul Q e o k d b) : FrameSum Q e o v u i k c := by
  obtain ⟨z,sum⟩ := frame_sum_total w (ad_axis w id') (ad_axis w kd) v u
  have rd := hs_axis w base
  obtain ⟨_,dz,_⟩ := am_total w rd z
  obtain ⟨_,dc,_⟩ := am_total w rd c
  have scaled := blend_scale w sum (aq_comm w id' rd) (aq_comm w kd rd) dz
  have eq := blend_unique w scaled (connection_cleared w base h pu pv dc) am_refl am_refl
  exact blend_move w sum am_refl am_refl ((am_cancel w nd dz dc).mpr eq)

theorem connection_unique (w : rw_marked Q e o f M D P)
    (h : ConnectionRead Q e o sign x y u v c) (g : ConnectionRead Q e o sign x y u v t) :
    SameRow Q c t := by
  obtain ⟨d,base⟩ := hs_total w sign am_unit am_unit x y
  have live : ¬ SameRow Q d o := by
    obtain ⟨_,resp,_⟩ := g
    exact fun z => ((response_iff w).mp resp).1 ((hs_zero w base).mp z)
  obtain ⟨_,a⟩ := signed_total w sign y u
  obtain ⟨_,b⟩ := signed_total w sign y v
  obtain ⟨_,dc,_⟩ := am_total w (hs_axis w base) c
  obtain ⟨_,dt,_⟩ := am_total w (hs_axis w base) t
  exact (am_cancel w live dc dt).mpr (blend_unique w
    (connection_cleared w base h a b dc) (connection_cleared w base g a b dt) am_refl am_refl)

/-- Change the second point by j in D C = φ(u)v + φ(v)u.
    The coefficient rule is D r + ψ(x) C = ψ(u)v + ψ(v)u.
    Neither the tensor formula nor any metric contraction is an input. -/
def CurvatureStep (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u j v r : X) :=
  ∃ d c a p q t, hs_pair Q e o sign e x e y d ∧ ConnectionRead Q e o sign x y u v c ∧
    SignedProbe Q e o sign j x a ∧ am_mul Q e o d r p ∧ am_mul Q e o a c q ∧
    RankShift Q e o sign j u v t ∧ IntrinsicSum Q p q t

theorem curvature_total (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (nd : ¬ SameRow Q d o) (u j v : X) :
    ∃ r, CurvatureStep Q e o sign x y u j v r := by
  obtain ⟨c,h⟩ := connection_total w base nd u v
  obtain ⟨a,g⟩ := signed_total w sign j x
  obtain ⟨q,ac,_⟩ := am_total w (signed_axis w g) c
  obtain ⟨t,m⟩ := trace_rank_total w sign j u v
  obtain ⟨p,qp⟩ := (an_group w).reversible.onto q t
  obtain ⟨r,dr⟩ := divide_vector w (hs_axis w base) nd p
  exact ⟨r,d,c,a,p,q,t,base,h,g,dr,ac,m,an_swap w qp⟩

theorem curvature_unique (w : rw_marked Q e o f M D P)
    (h : CurvatureStep Q e o sign x y u j v r) (g : CurvatureStep Q e o sign x y u j v s) :
    SameRow Q r s := by
  obtain ⟨d,_,_,_,_,_,base,first,pa,dr,ac,⟨_,_,pu,pv,t⟩,sum⟩ := h
  obtain ⟨_,_,_,_,_,_,other,second,pb,ks,bc,⟨_,_,gu,gv,l⟩,pair⟩ := g
  have qs := am_congr w ac bc (signed_unique w pa pb) (connection_unique w first second)
  have tl := blend_unique w t l (signed_unique w pu gu) (signed_unique w pv gv)
  have rs := (an_group w).cancel ((ag_rows w qs am_refl am_refl).mp (an_swap w sum))
    (an_swap w pair) tl
  obtain ⟨_,resp,_⟩ := first
  have live := fun z => ((response_iff w).mp resp).1 ((hs_zero w base).mp z)
  exact (am_cancel w live dr (am_move w ks (hs_unique w other base) am_refl am_refl)).mpr rs

/-- An exact finite secant check of the coefficient rule.
    N(C'−C) = D r at any two regular endpoints. -/
theorem connection_secant (w : rw_marked Q e o f M D P)
    (change : CurvatureStep Q e o sign x y u j v r)
    (yj : IntrinsicSum Q y j z) (next : hs_pair Q e o sign e x e z n)
    (first : ConnectionRead Q e o sign x y u v c)
    (second : ConnectionRead Q e o sign x z u v s)
    (base : hs_pair Q e o sign e x e y d) (cl : IntrinsicSum Q c l s)
    (dr : am_mul Q e o d r m) : am_mul Q e o n l m := by
  obtain ⟨_,_,_,_,q,t,b,h,px,kr,ak,⟨i,k,pu,pv,sum⟩,pq⟩ := change
  have ac := am_move w ak am_refl (connection_unique w h first) am_refl
  have mt := (ag_rows w (am_congr w kr dr (hs_unique w b base) am_refl) am_refl am_refl).mp pq
  obtain ⟨a,ua⟩ := signed_total w sign y u
  obtain ⟨b',vb⟩ := signed_total w sign y v
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨_,ai⟩ := total a i
  obtain ⟨_,bk⟩ := total b' k
  obtain ⟨A,dc,_⟩ := am_total w (hs_axis w base) c
  obtain ⟨B,nc,_⟩ := am_total w (hs_axis w next) c
  obtain ⟨C,ns,_⟩ := am_total w (hs_axis w next) s
  obtain ⟨_,nl,_⟩ := am_total w (hs_axis w next) l
  obtain ⟨_,at'⟩ := total A t
  have eq := blend_unique w (blend_sum w (connection_cleared w base first ua vb dc) sum ai bk at')
    (connection_cleared w next second (signed_second_sum w ua pu yj ai)
      (signed_second_sum w vb pv yj bk) ns) am_refl am_refl
  have ab := ad_right w (an_group w) (second_base_sum w base px yj next) dc ac nc
  have bm := defect_assoc w ab (an_swap w mt) ((ag_rows w am_refl am_refl eq).mp at')
  exact am_move w nl am_refl am_refl ((an_group w).cancel (ag_distrib w cl nc nl ns) bm am_refl)

#print axioms signed_second_sum
#print axioms second_base_sum
#print axioms connection_divide
#print axioms connection_unique
#print axioms CurvatureStep
#print axioms curvature_total
#print axioms curvature_unique
#print axioms connection_secant
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

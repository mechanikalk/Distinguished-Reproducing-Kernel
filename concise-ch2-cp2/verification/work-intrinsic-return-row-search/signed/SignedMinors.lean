import SignedProjection
import SignedDependence

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C T U : X × X × X}


/-- Alternating minors are additive in each row. The output representatives
    are specified by the same intrinsic sum used for the inputs. -/
theorem hp_minor_left (w : rw_marked Q e o f M D P)
    (h : hp_minor Q e o a b x y r) (g : hp_minor Q e o c d x y s)
    (ac : IntrinsicSum Q a c i) (bd : IntrinsicSum Q b d j)
    (rs : IntrinsicSum Q r s t) : hp_minor Q e o i j x y t := by
  obtain ⟨_,_,ay,bx,qr⟩ := h
  obtain ⟨_,_,cy,dx,vs⟩ := g
  obtain ⟨p,iy,_⟩ := am_total w (an_sum_axis w (ad_axis w ay) (ad_axis w cy) ac) y
  obtain ⟨q,jx,_⟩ := am_total w (an_sum_axis w (ad_axis w bx) (ad_axis w dx) bd) x
  exact ⟨p,q,iy,jx,raq_medial w qr vs (ad_right w (an_group w) bd bx dx jx) rs
    (ad_right w (an_group w) ac ay cy iy)⟩

theorem hp_minor_right (w : rw_marked Q e o f M D P)
    (h : hp_minor Q e o a b x y r) (g : hp_minor Q e o a b u v s)
    (xu : IntrinsicSum Q x u i) (yv : IntrinsicSum Q y v j)
    (rs : IntrinsicSum Q r s t) : hp_minor Q e o a b i j t := by
  obtain ⟨_,_,ay,bx,qr⟩ := h
  obtain ⟨_,_,av,bu,vs⟩ := g
  obtain ⟨p,aj,_⟩ := am_total w (ad_axis w ay) j
  obtain ⟨q,bi,_⟩ := am_total w (ad_axis w bx) i
  exact ⟨p,q,aj,bi,raq_medial w qr vs (ag_distrib w xu bx bu bi) rs
    (ag_distrib w yv ay av aj)⟩

theorem hp_minor_scale (w : rw_marked Q e o f M D P)
    (h : hp_minor Q e o a b x y r) (lk : am_mul Q e o l k m)
    (la : am_mul Q e o l a i) (lb : am_mul Q e o l b j)
    (kx : am_mul Q e o k x u) (ky : am_mul Q e o k y v)
    (mr : am_mul Q e o m r t) : hp_minor Q e o i j u v t := by
  obtain ⟨p,q,ay,bx,sum⟩ := h
  obtain ⟨s,mp,_⟩ := am_total w (ad_axis w mr) p
  obtain ⟨z,mq,_⟩ := am_total w (ad_axis w mr) q
  exact ⟨s,z,aq_quad w lk ay la ky mp,aq_quad w lk bx lb kx mq,
    ag_distrib w sum mq mr mp⟩

theorem hp_minor_self (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b)
    (la : am_mul Q e o l a i) (lb : am_mul Q e o l b j)
    (ka : am_mul Q e o k a u) (kb : am_mul Q e o k b v) :
    hp_minor Q e o i j u v o := by
  obtain ⟨p,ab,_⟩ := am_total w ra b
  obtain ⟨m,lk,_⟩ := am_total w (ad_axis w la) k
  have g := an_group w
  have zero : hp_minor Q e o a b a b o :=
    ⟨p,p,ab,aq_comm w ab rb,(g.reversible.toProbeSum.zero g.origin p).2⟩
  exact hp_minor_scale w zero lk la lb ka kb (am_zero_right w (am_closed w lk (ad_axis w ka)))

theorem hp_transpose (w : rw_marked Q e o f M D P)
    (rx : Aligned Q e x) (h : hp_minor Q e o a b x y r) :
    hp_minor Q e o a x b y r := by
  obtain ⟨p,q,ay,bx,sum⟩ := h
  exact ⟨p,q,ay,aq_comm w bx rx,sum⟩

/-- Pair the two off-diagonal terms of a determinant expansion. The
    negative contribution is obtained by reversing the two rows. -/
theorem hp_cross_pair (w : rw_marked Q e o f M D P)
    {a₀ a₁ b₀ b₁ x₀ x₁ y₀ y₁ : X}
    (rs : Aligned Q e s) (rt : Aligned Q e t)
    (ha : hp_minor Q e o a b x y m) (hu : hp_minor Q e o u v s t n)
    (au : am_mul Q e o a u a₀) (as' : am_mul Q e o a s a₁)
    (bv : am_mul Q e o b v b₀) (bt : am_mul Q e o b t b₁)
    (xu : am_mul Q e o x u x₀) (xs : am_mul Q e o x s x₁)
    (yv : am_mul Q e o y v y₀) (yt : am_mul Q e o y t y₁)
    (mn : am_mul Q e o m n r) :
    ∃ i j, hp_minor Q e o a₀ a₁ y₀ y₁ i ∧ hp_minor Q e o b₀ b₁ x₀ x₁ j ∧
      IntrinsicSum Q i j r := by
  obtain ⟨p,q,ay,bx,sum⟩ := ha
  obtain ⟨c,d,ut,vs,dn⟩ := hu
  obtain ⟨i,pn,_⟩ := am_total w (am_closed w ay (ad_axis w yt)) n
  obtain ⟨k,qn,_⟩ := am_total w (am_closed w bx (ad_axis w xu)) n
  obtain ⟨l,nl,_⟩ := (an_group w).inverse n
  obtain ⟨j,ql,_⟩ := am_total w (ad_axis w qn) l
  have forward : hp_minor Q e o u s v t n := ⟨c,d,ut,aq_comm w vs rs,dn⟩
  have back : hp_minor Q e o v t u s l := ⟨d,c,vs,aq_comm w ut rt,ro_back w dn nl⟩
  have kj := ag_distrib w nl qn ql (am_zero_right w (ad_axis w qn))
  exact ⟨i,j,hp_minor_scale w forward ay au as' yv yt pn,
    hp_minor_scale w back bx bv bt xu xs ql,
    ro_back w (an_swap w (ad_right w (an_group w) sum qn mn pn)) kj⟩

#print axioms hp_minor_left
#print axioms hp_minor_right
#print axioms hp_minor_scale
#print axioms hp_minor_self
#print axioms hp_transpose
#print axioms hp_cross_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

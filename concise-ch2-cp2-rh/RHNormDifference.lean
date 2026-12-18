import RHCompositePencil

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
variable {sign : Bool}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

variable {ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop}
variable {A' B' C' E' F' G' : X × X × X} {a' b' c' d' i' j' k' l' : X}

variable {α β γ δ ι κ ρ τ σ ω μ θ η ξ ψ φ : X}

/-- If a-k=i and b-k=j, then (a-k)(b-k)+k(a+b)=ab+k². -/
theorem norm_difference (w : rw_marked Q e o f M D P)
    (ka : IntrinsicSum Q k i a) (kb : IntrinsicSum Q k j b)
    (ab : am_mul Q e o a b c) (kk : am_mul Q e o k k d)
    (sm : IntrinsicSum Q a b s) (ks : am_mul Q e o k s t)
    (cd : IntrinsicSum Q c d z) (ij : am_mul Q e o i j r) :
    IntrinsicSum Q t r z := by
  have group := an_group w
  have rk := ad_axis w kk
  obtain ⟨l,ik,_⟩ := am_total w (ad_axis w ij) k
  obtain ⟨m,ib,_⟩ := am_total w (ad_axis w ij) b
  obtain ⟨p,ak,_⟩ := am_total w (ad_axis w ab) k
  obtain ⟨q,kb',_⟩ := am_total w rk b
  obtain ⟨h,lq⟩ := group.reversible.toProbeSum.total l q
  have lm := ag_distrib w kb ik ij ib
  have mc := ad_right w group ka kb' ib ab
  have kp := ad_right w group ka kk ik ak
  have pq := ag_distrib w sm (aq_comm w ak rk) kb' ks
  have rh := az_rotate w (an_swap w lm) lq (an_swap w mc)
  have dh := az_rotate w kp lq pq
  exact an_swap w (az_rotate w rh (an_swap w dh) cd)

/-- The two squared moduli in a compact diagonal are intrinsic norms. -/
theorem norm_diagonal (w : rw_marked Q e o f M D P)
    (up : am_star Q e o u p) (uu : NormAt Q e o u a) (vv : NormAt Q e o v b)
    (diag : hs_pair Q e o true v p v p i) : IntrinsicSum Q a b i := by
  obtain ⟨_,us,ua⟩ := uu
  obtain ⟨q,vq,vb⟩ := vv
  obtain ⟨c,ba⟩ := (an_group w).reversible.toProbeSum.total b a
  have pa := am_move w ua am_refl (am_star_congr w us up am_refl) am_refl
  have pp := hs_pair_product w up (aq_comm w pa (am_star_axis w (am_star_rev w up)))
  have h : hs_pair Q e o true v p v p c := ⟨q,b,a,a,vq,vb,pp,am_refl,ba⟩
  exact an_swap w ((ag_rows w am_refl am_refl (hs_unique w h diag)).mp ba)

/-- Write L=nN(x), K=nm, T=N(xv), S=N(xu). The two identities are
    TS=L² and T+S=L H, with H the energy at n. -/
theorem norm_products (w : rw_marked Q e o f M D P)
    (pn : ro_positive Q e o n) (uv : am_mul Q e o u v n) (up : am_star Q e o u p)
    (diag : hs_pair Q e o true v p v p i) (div : hs_div Q e o i n η)
    (xx : NormAt Q e o x ξ) (xv : am_mul Q e o x v a) (xu : am_mul Q e o x u c)
    (aa : NormAt Q e o a τ) (cc : NormAt Q e o c σ)
    (nx : am_mul Q e o n ξ ι) (ii : am_mul Q e o ι ι ψ) (ih : am_mul Q e o ι η θ) :
    am_mul Q e o τ σ ψ ∧ IntrinsicSum Q τ σ θ := by
  have rv := (hs_args w diag).1
  have rn := ad_axis w nx
  have rx := (norm_pair_axis w xx).1
  obtain ⟨b,uu⟩ := scalar_norm w (ad_axis w uv)
  obtain ⟨d,vv⟩ := scalar_norm w rv
  obtain ⟨g,nn,_⟩ := am_total w rn n
  obtain ⟨_,ss,_⟩ := am_total w rx ξ
  have db := norm_mul w vv uu (aq_comm w uv rv) ⟨n,ro_self w pn.1,nn⟩
  have xt := norm_mul w xx vv xv aa
  have xs := norm_mul w xx uu xu cc
  have xn := aq_comm w nx rx
  have ts := aq_quad w ss db xt xs (aq_quad w xn xn ss nn ii)
  have nh := (hs_div_exact w rn pn.2).mp div
  obtain ⟨_,xi,_⟩ := am_total w rx i
  have eq := am_assoc w xn (aq_comm w nh rn) ih xi
  exact ⟨ts,ag_distrib w (an_swap w (norm_diagonal w up uu vv diag)) xt xs
    (am_move w xi am_refl am_refl (am_rev eq))⟩

/-- L²+K²=L K J for J the energy at m. -/
theorem norm_square_sum (w : rw_marked Q e o f M D P)
    (pm : ro_positive Q e o m) (xy : am_mul Q e o x y m) (xl : am_star Q e o x l)
    (diag : hs_pair Q e o true y l y l j) (div : hs_div Q e o j m γ)
    (xx : NormAt Q e o x ξ) (nm : am_mul Q e o n m k) (nx : am_mul Q e o n ξ ι)
    (ii : am_mul Q e o ι ι ψ) (kk : am_mul Q e o k k ω)
    (ik : am_mul Q e o ι k μ) (mj : am_mul Q e o μ γ φ) : IntrinsicSum Q ψ ω φ := by
  have rn := ad_axis w nm
  have rm := am_closed w xy (hs_args w diag).1
  have rx := (norm_pair_axis w xx).1
  obtain ⟨b,yy⟩ := scalar_norm w (hs_args w diag).1
  obtain ⟨g,nn,_⟩ := am_total w rn n
  obtain ⟨s,ss,_⟩ := am_total w rx ξ
  obtain ⟨t,mm,_⟩ := am_total w rm m
  obtain ⟨h,xj,_⟩ := am_total w rx j
  obtain ⟨q,xm,_⟩ := am_total w rx m
  have sum := ag_distrib w (norm_diagonal w xl xx yy diag) ss
    (norm_mul w xx yy xy ⟨m,ro_self w pm.1,mm⟩) xj
  have jm := (hs_div_exact w rm pm.2).mp div
  have qj := am_compose w xm (aq_comm w jm rm) xj
  have gq := aq_quad w nx nm nn xm ik
  obtain ⟨_,gh,_⟩ := am_total w (ad_axis w gq) h
  have out := am_move w gh am_refl am_refl (am_rev (am_assoc w gq qj mj gh))
  exact ag_distrib w sum (aq_quad w nx nx nn ss ii) (aq_quad w nm nm nn mm kk) out

#print axioms norm_difference
#print axioms norm_diagonal
#print axioms norm_products
#print axioms norm_square_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

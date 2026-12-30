import RHBasisSwing

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c a' b' c' d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop} {I J N : X → Prop}
variable {F G H : (X → X → Prop) → X → Prop}

variable {α β γ δ ρ σ τ ε θ ν μ ξ η φ ψ χ : X}

/-- The scalar polynomial identity behind the three adjacent rows.
    Put s=n+j, d=n−j, a=s(s+1), b=ds, p=d(d−1), u=j(j+1).
    Then αa+γp=βb+δu. This proof uses addition and multiplication
    on points and never assumes a field of external scalars. -/
theorem basis_scalar (w : rw_marked Q e o f M D P)
    (bal : BasisBalance Q e o n α β γ δ)
    (jd : IntrinsicSum Q j d n) (ns : IntrinsicSum Q n j s)
    (jk : IntrinsicSum Q j e k) (td : IntrinsicSum Q t e d)
    (sh : IntrinsicSum Q s e h) (ju : am_mul Q e o j k u)
    (sa : am_mul Q e o s h a) (db : am_mul Q e o d s b) (dp : am_mul Q e o d t p)
    (aa : am_mul Q e o α a ρ) (bb : am_mul Q e o β b σ)
    (cp : am_mul Q e o γ p τ) (du : am_mul Q e o δ u ε)
    (bd : IntrinsicSum Q σ ε z) : IntrinsicSum Q ρ τ z := by
  obtain ⟨g,i,l,q,ng,ni,ii,cg,ac,lq,qb,qq,_,_⟩ := bal
  have group := an_group w
  have add := group.reversible.toProbeSum.total
  have rα := ad_axis w aa
  have rγ := ad_axis w cp
  have rl := an_sum_axis w rα rγ ac
  have rj := ad_axis w ju
  have rn := ad_axis w ni
  have ri := am_closed w ni (an_sum_axis w rn rn ng)
  obtain ⟨v,jv⟩ := add j k
  have dh := az_rotate w (an_swap w jd) jv ((rc_add_step w jk ns).mpr sh)
  have tk := az_rotate w td (an_swap w jk) (an_swap w jd)
  have ts := az_rotate w tk (an_swap w jv) ns
  obtain ⟨_,sv,_⟩ := am_total w (ad_axis w sa) v
  obtain ⟨_,dv,_⟩ := am_total w (ad_axis w db) v
  have ba := ag_distrib w dh (aq_comm w db (ad_axis w sa)) sv sa
  have pb := ag_distrib w ts dp dv db
  obtain ⟨μ,lj,_⟩ := am_total w rl j
  obtain ⟨x,im⟩ := add i μ
  obtain ⟨y,xv,_⟩ := am_total w (an_sum_axis w ri (am_closed w lj rj) im) v
  obtain ⟨r,br⟩ := add b b
  have swing := basis_swing w jd ns jk jv db ju ng ni ii lq qb qq lj im xv du br
  obtain ⟨_,cd,_⟩ := am_total w rγ d
  obtain ⟨_,as',_⟩ := am_total w rα s
  have offset := basis_offset w jd ns ni cg ac lj im cd as'
  obtain ⟨_,cv,_⟩ := am_total w (am_closed w cd (ad_axis w db)) v
  obtain ⟨_,av,_⟩ := am_total w (am_closed w as' (ad_axis w sa)) v
  have shift := ad_right w group offset cv xv av
  obtain ⟨f',ab,_⟩ := am_total w rα b
  obtain ⟨_,cb,_⟩ := am_total w rγ b
  obtain ⟨_,lb,_⟩ := am_total w rl b
  obtain ⟨_,qx,_⟩ := am_total w (an_sum_axis w rl am_unit lq) b
  have lr := az_rotate w (ad_right w group lq lb am_one_left qx) br
    (ad_right w group qb qx am_one_left bb)
  have ly := az_rotate w lr swing bd
  obtain ⟨_,sum⟩ := add f' τ
  have first := defect_assoc w sum (ag_distrib w pb cp (contact_path w cd dv cv) cb)
    (ad_right w group ac ab cb lb)
  exact an_swap w (az_rotate w (an_swap w sum)
    (ag_distrib w ba ab (contact_path w as' sv av) aa) (az_rotate w first shift ly))

/-- The constant coefficient has no predecessor. Its identity is
    α(n+1)+γ(n−1)=βn. -/
theorem basis_constant (w : rw_marked Q e o f M D P)
    (bal : BasisBalance Q e o n α β γ δ)
    (mn : IntrinsicSum Q m e n) (nr : IntrinsicSum Q n e r)
    (ar : am_mul Q e o α r x) (bn : am_mul Q e o β n y) (cm : am_mul Q e o γ m z) :
    IntrinsicSum Q x z y := by
  obtain ⟨g,h,p,q,ng,_,_,cg,ac,pq,qb,_,_,_⟩ := bal
  have group := an_group w
  have rα := ad_axis w ar
  have rγ := ad_axis w cm
  have rp := an_sum_axis w rα rγ ac
  obtain ⟨i,ai,_⟩ := am_total w rα n
  obtain ⟨_,cn,_⟩ := am_total w rγ n
  obtain ⟨_,pn,_⟩ := am_total w rp n
  obtain ⟨_,qn,_⟩ := am_total w (an_sum_axis w rp am_unit pq) n
  have pg := az_rotate w (ad_right w group pq pn am_one_left qn) ng
    (ad_right w group qb qn am_one_left bn)
  obtain ⟨_,sum⟩ := group.reversible.toProbeSum.total i z
  have tmp := defect_assoc w sum (ag_distrib w mn cm (am_one_right w rγ) cn)
    (ad_right w group ac ai cn pn)
  exact an_swap w (az_rotate w (an_swap w sum) (ag_distrib w nr ai (am_one_right w rα) ar)
    (az_rotate w tmp cg pg))

#print axioms basis_scalar
#print axioms basis_constant
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

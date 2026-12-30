import BZaOrbitScale
import BZaOrbitShift
import BZaOrbitMark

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

variable {C' D' : X}

/-- The original abscissa x supplies the translated label ux − h.
    Its ordinate scan uses the same multiplier v at every abscissa.
    Neither change omits any residue of the prime scan. -/
theorem bza_orbit (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hq : rc_count Q e o q) (qp : Smaller Q e o q p) (nq : ¬ SameRow Q q o)
    (hh : rc_count Q e o h)
    (ht : rc_count Q e o t) (tp : Smaller Q e o t p) (nt : ¬ SameRow Q t o)
    (orbit : BZaOrbit Q e o A B q h t C' D' E)
    (left : BZaTrace Q e o p e o A B s) (right : BZaTrace Q e o p q C' D' E u) :
    SameRow Q s u := by
  obtain ⟨r,z,j,l,m,n,a,b,f',g,k,α,β,γ,i,qh,rr,zr,ch,ql,qm,Al,Bm,tt,nn,nf,
    af,jk,bg,rh,ak,bh,gi⟩ := orbit
  obtain ⟨U,V,J,R,Z,hU,nU,hV,nV,uu,qj,ru,vv,rA,zB⟩ := bza_orbit_factors w hp hq
    (bza_orbit_live w hp hq qp nq) ht (bza_orbit_live w hp ht tp nt) ql qm Al Bm tt nn nf af bg
  have hr := count_mul w hq hh qh
  have hC := count_add w (count_add w hr hr rr) hr zr
  have hR := count_mul w hq (count_mul w hU hU uu) qj
  have hZ := count_mul w hV hV vv
  have hk := whole_mul w (.inl hR) hA rA
  have hi := whole_mul w (.inl hZ) hB zB
  have hD := whole_add w (.inl (count_mul w hC hh ch)) hk jk
  have hβ := whole_add w (.inl (count_mul w hr hh rh)) hk ak
  have hE := whole_add w (whole_mul w hβ (.inl hh) bh) hi gi
  have he : Whole Q e o e := .inl (count_one w)
  have ho : Whole Q e o o := .inl (rc_null am_refl)
  have grp := an_group w
  obtain ⟨d,hd⟩ := grp.reversible.onto h o
  refine bza_perm w hp (whole_neg w (.inl hh) hd) (.inl hU) nU
    (bza_cells w hp he ho hA hB) (bza_cells w hp (.inl hq) (.inl hC) hD hE) ?_ left right
  rintro x y c e' v t' hx _ hy _ ux dv ty ⟨l',eval,first⟩ ⟨m',read,last⟩
  have hl := bza_eval_whole w he ho hA hB hx eval
  have hm := bza_eval_whole w (.inl hq) (.inl hC) hD hE hy read
  obtain ⟨s',zs,_⟩ := am_total w (cd_axis w hZ) l'
  have hs := whole_mul w (.inl hZ) hl zs
  obtain ⟨j',sign⟩ := (bza_sign w hp hs).1
  have eq := bza_orbit_sign w hp hl hV nV vv zs first sign
  have scaled := bza_orbit_eval w hq hU hx uu qj ru rA zB ux eval zs
  obtain ⟨y',yh⟩ := grp.reversible.toProbeSum.total y h
  have moved := bza_orbit_expand w hq hh hy yh qh rr zr ch jk rh ak bh gi read
  have th := defect_assoc w (an_swap w dv) (an_swap w hd)
    (grp.reversible.toProbeSum.zero (ra_origin w) v).2
  have vy := bv_add w hp ty (bv_equal w hp am_refl) th yh
  have sm := bza_eval_at w hp (.inl hq) ho hk (count_add w hy hh yh)
    (bv_equal w hp am_refl) (bv_equal w hp am_refl) (bv_equal w hp am_refl)
    (bv_equal w hp am_refl) vy scaled moved
  exact am_trans eq (bza_sign_eq w hp hs hm sm sign last)

#print axioms bza_orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

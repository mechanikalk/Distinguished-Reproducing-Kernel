import BZaOrbitBase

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

variable {f' : X}

theorem bza_orbit_live (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (xp : Smaller Q e o x p) (nx : ¬ SameRow Q x o) :
    ¬ BVNull Q e o p x := by
  intro hit
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact nx (bv_unique w hp hx (rc_null am_refl) xp ⟨p,hp.1,hp.2.1,(zero p).1⟩
    (bv_equal w hp am_refl) ⟨x,(zero x).1,hit⟩)

/-- Take u = qt² and v = (qt)u. The two nonzero multipliers satisfy
    v² = (qu²)u, and scale both coefficients without any division. -/
theorem bza_orbit_factors (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hq : rc_count Q e o q) (nq : ¬ BVNull Q e o p q)
    (ht : rc_count Q e o t) (nt : ¬ BVNull Q e o p t)
    (ql : hs_cube Q e o q l) (qm : am_mul Q e o q l m)
    (Al : am_mul Q e o A l a) (Bm : am_mul Q e o B m b)
    (tt : am_mul Q e o t t n) (nn : am_mul Q e o n n f') (nf : am_mul Q e o n f' g)
    (af : am_mul Q e o a f' k) (bg : am_mul Q e o b g i) :
    ∃ u v j r z, rc_count Q e o u ∧ ¬ BVNull Q e o p u ∧
      rc_count Q e o v ∧ ¬ BVNull Q e o p v ∧ am_mul Q e o u u j ∧
      am_mul Q e o q j r ∧ am_mul Q e o r u z ∧ am_mul Q e o v v z ∧
      am_mul Q e o r A k ∧ am_mul Q e o z B i := by
  obtain ⟨d,qq,qd⟩ := ql
  have hl := count_mul w hq (count_mul w hq hq qq) qd
  have hn := count_mul w ht ht tt
  have hf := count_mul w hn hn nn
  obtain ⟨u,hu,qn⟩ := cd_mul w hq hn
  obtain ⟨h,hh,qt⟩ := cd_mul w hq ht
  obtain ⟨v,hv,hu'⟩ := cd_mul w hh hu
  obtain ⟨j,_,uu⟩ := cd_mul w hu hu
  obtain ⟨r,_,lf⟩ := cd_mul w hl hf
  obtain ⟨z,_,mg⟩ := cd_mul w (count_mul w hq hl qm) (count_mul w hn hf nf)
  have qj := bhc_assoc w qd (aq_quad w qn qn qq nn uu) lf
  have ur := aq_quad w qm nf qn lf mg
  obtain ⟨c,_,hsq⟩ := cd_mul w hh hh
  have qu := bhc_assoc w qq qn (aq_quad w qt qt qq tt hsq)
  have cj := am_compose w (aq_comm w qu (cd_axis w hu)) qj ur
  have vv := aq_quad w hsq uu hu' hu' cj
  have nz : ¬ BVNull Q e o p n :=
    fun hit => (bcv_null_factors w hp (.inl ht) (.inl ht) tt hit).elim nt nt
  have nu : ¬ BVNull Q e o p u :=
    fun hit => (bcv_null_factors w hp (.inl hq) (.inl hn) qn hit).elim nq nz
  have nh : ¬ BVNull Q e o p h :=
    fun hit => (bcv_null_factors w hp (.inl hq) (.inl ht) qt hit).elim nq nt
  have nv : ¬ BVNull Q e o p v :=
    fun hit => (bcv_null_factors w hp (.inl hh) (.inl hu) hu' hit).elim nh nu
  exact ⟨u,v,j,r,z,hu,nu,hv,nv,uu,qj,aq_comm w ur (cd_axis w (count_mul w hl hf lf)),vv,
    aq_comm w (bhc_assoc w Al lf af) (cd_axis w (count_mul w hl hf lf)),
    aq_comm w (bhc_assoc w Bm mg bg) (cd_axis w (count_mul w hv hv vv))⟩

/-- Evaluation at ux multiplies the original reading by v². -/
theorem bza_orbit_eval (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (hu : rc_count Q e o u) (hx : rc_count Q e o x)
    (uu : am_mul Q e o u u j) (qj : am_mul Q e o q j r) (ru : am_mul Q e o r u z)
    (rA : am_mul Q e o r A k) (zB : am_mul Q e o z B i)
    (ux : am_mul Q e o u x y) (eval : BZaEval Q e o e o A B x s)
    (zs : am_mul Q e o z s a) : BZaEval Q e o q o k i y a := by
  obtain ⟨_,m,_,d,b,ex,lo,mx,na,dx,bb⟩ := eval
  have xm := am_trans (am_congr w am_one_left ex am_refl am_refl) ((rc_add_zero w am_refl).mp lo)
  have xx := am_move w mx (am_rev xm) am_refl am_refl
  have hy := count_mul w hu hx ux
  obtain ⟨l,hl,qy⟩ := cd_mul w hq hy
  obtain ⟨_,_,ly⟩ := cd_mul w hl hy
  obtain ⟨_,_,yy⟩ := cd_mul w hy hy
  have rn := am_compose w qj (aq_quad w ux ux uu xx yy) (bhc_assoc w qy yy ly)
  obtain ⟨c,rd,_⟩ := am_total w (ad_axis w ru) d
  obtain ⟨v,zb,_⟩ := am_total w (ad_axis w zs) b
  exact ⟨l,l,_,c,v,qy,(rc_add_zero w am_refl).mpr am_refl,ly,ag_distrib w na rn rA rd,
    aq_quad w ru dx rd ux zb,ag_distrib w bb zb zB zs⟩

#print axioms bza_orbit_live
#print axioms bza_orbit_factors
#print axioms bza_orbit_eval
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

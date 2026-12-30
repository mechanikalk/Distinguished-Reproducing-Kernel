import ParticleCovarianceRecover

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f r t x y z : X}
variable {T' R' S' U' A' B' C' H' I' J' : X → X → Prop}

/-- The sum of the three area outputs is the difference between
    the complementary images. One distinct pair makes this sum
    nonzero. Preserving the formula then forces unit area gain. -/
theorem particle_covariance_necessary (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (kt : TableAction K T')
    (pass : ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v))
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J')
    (ah : SectionMove T' A' H') (bi : SectionMove T' B' I') (cj : SectionMove T' C' J')
    (formula : ∀ x y u v h, R' x y → AreaOutput Q e o f H' x u →
      AreaOutput Q e o f I' x v → AreaOutput Q e o f J' x h →
      ∃ p q d, IntrinsicSum Q y y p ∧ IntrinsicSum Q u v q ∧
        IntrinsicSum Q q h d ∧ IntrinsicSum Q p d x)
    (xy : R' x y) (xz : S' x z)
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (different : ¬ SameRow Q y z)
    (point : ∀ x y, U' x y ↔ ∃ u v h p q d, AreaOutput Q e o f A' x u ∧
      AreaOutput Q e o f B' x v ∧ AreaOutput Q e o f C' x h ∧
      IntrinsicSum Q y y p ∧ IntrinsicSum Q u v q ∧
      IntrinsicSum Q q h d ∧ IntrinsicSum Q p d x) :
    ∀ x y u v a, T' x u → T' y v → wa Q e f o x y a → wa Q e f o u v a := by
  obtain ⟨i,ix⟩ := kt.onto x
  obtain ⟨j,jy⟩ := kt.onto y
  obtain ⟨a,b,c,p,q,s,ia,ib,ic,jj,ab,qc,ps⟩ :=
    (point i j).mp ((pass i j x y ix jy).mpr xy)
  obtain ⟨u,xu,_⟩ := particle_area_total w kc two three ph x
  obtain ⟨v,xv,_⟩ := particle_area_total w kc two three pi x
  obtain ⟨h,xh,_⟩ := particle_area_total w kc two three pj x
  obtain ⟨l,m,n,yy,uv,mh,ln⟩ := formula x y u v h xy xu xv xh
  have law := an_group w
  have live : ¬ SameRow Q n o := by
    intro no
    have lo := (ag_rows w am_refl no am_refl).mp ln
    have lx := law.single (law.reversible.toProbeSum.zero (ra_origin w) l).2 lo
    exact different (law.cancel yy (back x y z xy xz) lx)
  obtain ⟨d,_,⟨g,_,dg⟩,_,det⟩ := particle_alternating_area w kc lp kt
  have rd := ad_axis w dg
  have scaled : ∀ F' G' : X → X → Prop, PowerSpace Q e o K r G' →
      SectionMove T' F' G' → ∀ a u, AreaOutput Q e o f F' i a →
      AreaOutput Q e o f G' x u → ∃ A, T' a A ∧ am_mul Q e o d u A := by
    intro F' G' pg fg a u ia xu
    obtain ⟨A,aA⟩ := kt.total a
    obtain ⟨k,du,_⟩ := am_total w rd u
    have ps := (particle_power_space w kc lp r).2.1.1 d G' rd pg
    have kA := particle_area_unique w kc two three ps (particle_closure_scale w xu du)
      (particle_rotation_transport w kc lp kt rd det fg ix aA ia)
    exact ⟨A,aA,am_move w du am_refl am_refl kA⟩
  obtain ⟨A,aA,du⟩ := scaled A' H' ph ah a u ia xu
  obtain ⟨B,bB,dv⟩ := scaled B' I' pi bi b v ib xv
  obtain ⟨C,cC,dh⟩ := scaled C' J' pj cj c h ic xh
  obtain ⟨Y,pY⟩ := kt.total p
  obtain ⟨V,qV⟩ := kt.total q
  obtain ⟨N,sN⟩ := kt.total s
  obtain ⟨_,_,add,_⟩ := hs_action_linear w kc lp kt
  have lY := law.single yy (add jy jy pY jj)
  have nN := law.cancel ln ((ag_rows w lY am_refl am_refl).mpr (add pY sN ix ps)) am_refl
  obtain ⟨U,dm,_⟩ := am_total w rd m
  have UV := law.single (ag_distrib w uv du dv dm) (add aA bB qV ab)
  obtain ⟨k,dn,_⟩ := am_total w rd n
  have kN := law.single ((ag_rows w UV am_refl am_refl).mp (ag_distrib w mh dm dh dn))
    (add qV cC sN qc)
  have de := particle_action_cancel w live (am_move w dn am_refl am_refl
    (am_trans kN (am_rev nN))) am_one_left
  intro i j a b c ia jb ij
  exact det i j a b c c ia jb ij (am_move w am_one_left (am_rev de) am_refl am_refl)

#print axioms particle_covariance_necessary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

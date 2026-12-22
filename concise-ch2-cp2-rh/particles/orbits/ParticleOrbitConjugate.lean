import ParticleOrbitReference

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P R' F' G' : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f r t u : X}

/-- A reversal carries a line to its partner at the reversed unit.
    Conjugating a motion reverses the pairing twice. The resulting
    action has all names of its output rows, even when the reversal
    reaches only one name. The partner gain is the adjoint gain. -/
theorem particle_orbit_conjugate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (fg : PartnerRead Q e o R' F' G') (unit : ap_value Q e o u u e)
    (line : LineAt Q e o K L u F') :
    ∃ v, ap_value Q e o v v e ∧ LineAt Q e o K L v G' := by
  have flip : ∀ {x y p q}, R' x p → R' y q → ∀ a, ap_value Q e o x y a ↔ ap_value Q e o q p a :=
    (particle_reverse_pair w kc lp rev.1).mp rev
  obtain ⟨v,uv⟩ := rev.1 u
  refine ⟨v,(flip uv uv e).mp unit,?_⟩
  intro S ks _ fix
  let T := fun x y => ∃ p q z, R' x p ∧ S p q ∧ R' z q ∧ SameRow Q z y
  have kt : TableAction K T := by
    apply hs_pair_to_action w kc lp
    · intro x
      obtain ⟨p,xp⟩ := rev.1 x
      obtain ⟨q,pq⟩ := ks.total p
      obtain ⟨z,b,zb,bq⟩ := particle_partner_onto w kc lp rev cells q
      have pb := ks.respects am_refl ((hs_point_rows w kc lp q b).2.mp (am_rev bq)) pq
      exact ⟨z,p,b,z,xp,pb,zb,am_refl⟩
    · rintro x y z ⟨p,q,i,xp,pq,iq,iy⟩ yz
      exact ⟨p,q,i,xp,pq,iq,am_trans iy yz⟩
    rintro x y i j a ⟨p,q,k,xp,pq,kq,ki⟩ ⟨m,n,l,ym,mn,ln,lj⟩ xy
    have mp := (flip xp ym a).mp xy
    have nq := (hs_action_linear w kc lp ks).1 mn pq mp
    exact ap_compat w ((flip kq ln a).mpr nq) ki lj am_refl
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  have uu : T u u := ⟨v,v,u,uv,fix,uv,am_refl⟩
  obtain ⟨h,gain⟩ := line T kt ((hs_same_group sol T).2.mp kt) uu
  obtain ⟨d,fu⟩ := (particle_span w kc two three sf u).1
  obtain ⟨k,rk,hk,_⟩ := am_star_total w (ad_axis w (gain u u d d uu fu fu))
  refine ⟨k,?_⟩
  intro x y a b xy gx gy
  obtain ⟨p,i,pi,ix⟩ := particle_partner_onto w kc lp rev cells x
  obtain ⟨q,j,qj,jy⟩ := particle_partner_onto w kc lp rev cells y
  have ij := ks.respects ((hs_point_rows w kc lp x i).2.mp (am_rev ix))
    ((hs_point_rows w kc lp y j).2.mp (am_rev jy)) xy
  obtain ⟨m,fm⟩ := (particle_span w kc two three sf p).1
  obtain ⟨n,fn'⟩ := (particle_span w kc two three sf q).1
  have ma := fg p i m a pi fm (particle_partner_input w kc sg gx (am_rev ix))
  have nb := fg q j n b qj fn' (particle_partner_input w kc sg gy (am_rev jy))
  have hm := gain p q m n ⟨i,j,q,pi,ij,qj,am_refl⟩ fm fn'
  obtain ⟨_,ka,_⟩ := am_total w rk a
  exact am_move w ka am_refl am_refl (am_star_congr w (ac_star_product w hk ma hm ka) nb am_refl)

#print axioms particle_orbit_conjugate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

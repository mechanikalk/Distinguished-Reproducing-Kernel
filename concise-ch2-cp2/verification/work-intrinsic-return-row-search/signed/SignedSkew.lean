import SignedPhaseGap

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

/-- Distinct scalars with equal cubes satisfy c² + cd + d² = 0.
    Express the result as (c+d)² = cd to compare it with the ball bound. -/
theorem hs_equal_cubes (w : rw_marked Q e o f M D P)
    (h : hs_cube Q e o c r) (g : hs_cube Q e o d s)
    (ne : ¬ SameRow Q c d) (rs : SameRow Q r s)
    (sum : IntrinsicSum Q c d k) (cd : am_mul Q e o c d p) :
    am_mul Q e o k k p := by
  obtain ⟨a,cc,ca⟩ := h
  obtain ⟨b,dd,db⟩ := g
  have rc := ad_axis w cc
  have rd := ad_axis w dd
  have dc := aq_comm w cd rd
  have rk := an_sum_axis w rc rd sum
  obtain ⟨u,ck,_⟩ := am_total w rc k
  obtain ⟨v,dk,_⟩ := am_total w rd k
  have ap := ag_distrib w sum cc cd ck
  have pb := ag_distrib w sum dc dd dk
  obtain ⟨t,ut⟩ := (an_group w).reversible.toProbeSum.total u b
  have rt := an_sum_axis w (am_closed w ck rk) (am_closed w dd rd) ut
  obtain ⟨m,da,_⟩ := am_total w rd a
  obtain ⟨n,dp,_⟩ := am_total w rd p
  obtain ⟨_,cp,_⟩ := am_total w rc p
  obtain ⟨_,cb,_⟩ := am_total w rc b
  have pm := az_actions w (ap_star_add w) dc cp cc da
  have bn := az_actions w (ap_star_add w) dd cb cd dp
  obtain ⟨_,cu,_⟩ := am_total w rc u
  obtain ⟨_,du,_⟩ := am_total w rd u
  obtain ⟨_,ct,_⟩ := am_total w rc t
  obtain ⟨_,dt,_⟩ := am_total w rd t
  have rm := ag_distrib w ap ca (am_move w cp am_refl am_refl pm) cu
  have mn := ag_distrib w ap da dp du
  have cn := ag_distrib w ut cu (am_move w cb am_refl am_refl bn) ct
  have eq := (an_group w).single
    ((ag_rows w rs am_refl am_refl).mp (az_rotate w rm mn cn))
    (an_swap w (ag_distrib w ut du db dt))
  have zero := (ro_cases w t).resolve_right (fun nt => ne
    ((am_cancel w nt (aq_comm w ct rt) (aq_comm w dt rt)).mpr eq))
  have uv := az_rotate w ((ag_rows w am_refl am_refl zero).mp ut) (an_swap w pb)
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) p).1
  obtain ⟨_,kk,_⟩ := am_total w rk k
  exact am_move w kk am_refl am_refl
    ((an_group w).single (ad_right w (an_group w) sum ck dk kk) uv)

/-- If the two plane readings are nonidentical opposites, the shifted
    factors have sum 2 and product 1 + ab < 2. A cubic collision would
    give product 4. The strict comparison comes from the two ball tests. -/
theorem hs_skew_cubes (w : rw_marked Q e o f M D P)
    (hx : rball Q e o x) (hy : rball Q e o y)
    (xy : ap_value Q e o x y a) (yx : ap_value Q e o y x b)
    (ab : IntrinsicSum Q a b o) (ne : ¬ SameRow Q a b)
    (h : ac_shift Q e o a r) (g : ac_shift Q e o b s) : ¬ SameRow Q r s := by
  intro rs
  obtain ⟨c,_,ec,cc,cr⟩ := h
  obtain ⟨d,_,ed,dd,ds⟩ := g
  have group := an_group w
  obtain ⟨k,_,ee,_⟩ := ah_sum w am_unit am_unit
  have sum := raq_medial w ee ab ec ed (group.reversible.toProbeSum.zero group.origin k).2
  obtain ⟨p,ap,_⟩ := am_total w xy.1 b
  obtain ⟨u,au,_⟩ := am_total w xy.1 d
  obtain ⟨v,cd,_⟩ := am_total w (ad_axis w cc) d
  obtain ⟨t,et⟩ := group.reversible.toProbeSum.total e p
  have du := ad_right w group ec am_one_left au cd
  have pu := an_swap w (ag_distrib w ed (am_one_right w xy.1) ap au)
  have tv := raq_medial w ed pu et (an_swap w ab) du
  have eq := group.single tv (group.reversible.toProbeSum.zero group.origin t).2
  have vk := ro_lt_rows w ((ro_translate w et ee).mp (rball_cross w hx hy xy yx ap))
    (am_rev eq) am_refl
  have kk := hs_equal_cubes w ⟨_,cc,cr⟩ ⟨_,dd,ds⟩
    (fun z' => ne (group.cancel ec ed z')) rs sum cd
  have kv : ro_less Q e o k v :=
    ⟨k,ro_rise w (ro_unit w).1 (ro_unit w) ee,ad_right w group ee am_one_left am_one_left kk⟩
  exact ro_reverse w vk kv

theorem hs_inverse_flip (w : rw_marked Q e o f M D P)
    (h : ac_recip Q e o a b) : ac_recip Q e o b a := by
  rcases h with ⟨ao,bo⟩|mul
  · exact .inl ⟨bo,ao⟩
  exact .inr (am_reverse w mul)

/-- The skew-plane distinction survives both returned cells. -/
theorem hs_skew_cells (w : rw_marked Q e o f M D P)
    (hx : rball Q e o x) (hy : rball Q e o y)
    (xy : ap_value Q e o x y a) (yx : ap_value Q e o y x b)
    (ab : IntrinsicSum Q a b o) (ne : ¬ SameRow Q a b) :
    ∃ i j k l, ac_compact Q e o x y i ∧ ac_compact Q e o y x j ∧ ¬ SameRow Q i j ∧
      ac_partner Q e o x y k ∧ ac_partner Q e o y x l ∧ ¬ SameRow Q k l := by
  obtain ⟨i,ai,ri⟩ := ac_shift_total w xy.1
  obtain ⟨j,bj,rj⟩ := ac_shift_total w yx.1
  obtain ⟨k,jk⟩ := ac_recip_total w rj
  obtain ⟨l,il⟩ := ac_recip_total w ri
  have ij := hs_skew_cubes w hx hy xy yx ab ne ai bj
  exact ⟨i,j,k,l,⟨a,xy,ai⟩,⟨b,yx,bj⟩,ij,⟨a,b,j,xy,ab,bj,jk⟩,
    ⟨b,a,i,yx,an_swap w ab,ai,il⟩,
    fun kl => ij (ac_recip_unique w (hs_inverse_flip w il) (hs_inverse_flip w jk) (am_rev kl))⟩

/-- Reflection of both input points reverses the ordered cell in each
    returned table. The same output representative can be reused. -/
theorem hs_reflect_cells (w : rw_marked Q e o f M D P)
    (xu : hs_mirror Q e o f (e,x) (e,u)) (yv : hs_mirror Q e o f (e,y) (e,v)) :
    (ac_compact Q e o x y r → ac_compact Q e o v u r) ∧
    (ac_partner Q e o x y s → ac_partner Q e o v u s) := by
  constructor
  · intro h
    obtain ⟨a,ab,ar⟩ := (hs_compact w).mp h
    exact (hs_compact w).mpr ⟨a,(hs_mirror_law w true xu yv a).mp ab,ar⟩
  intro h
  obtain ⟨b,t,ab,bt,ts⟩ := (hs_partner w).mp h
  exact (hs_partner w).mpr ⟨b,t,(hs_mirror_law w false xu yv b).mp ab,bt,ts⟩

/-- A single interior example distinguishes exact reproduction from
    simultaneous preservation of all pair measurements of both signs. -/
def hs_orientation_test (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) :=
  ∃ x y z i j k l, IntrinsicSum Q x x e ∧ rball Q e o x ∧ rball Q e o y ∧ rball Q e o z ∧
    am_star Q e o x x ∧ am_star Q e o y z ∧
    K x y i ∧ K x z j ∧ ¬ SameRow Q i j ∧ L x y k ∧ L x z l ∧ ¬ SameRow Q k l ∧
    ∀ sign, (∀ diag prod, hs_packet Q e o sign (hs_triad e o x y) diag prod ↔
      hs_packet Q e o sign (hs_triad e o x z) diag prod) ∧
    (∃ q t, hs_omega Q e o sign (e,o) (e,x) (e,y) q ∧
      hs_omega Q e o sign (e,o) (e,x) (e,z) t ∧ am_star Q e o q t ∧ ¬ SameRow Q q t)

theorem hs_exact_gap (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    hs_orientation_test Q e o K L := by
  obtain ⟨x,y,z,half,hx,hy,hz,sx,yz,⟨_,_,xy,yx,ab,ne⟩,both⟩ := hs_shared_packets w
  obtain ⟨i,j,k,l,ki,kj,ij,lk,ll,kl⟩ := hs_skew_cells w hx hy xy yx ab ne
  have rev := hs_reflect_cells w (r := j) (s := l) (hs_scalar_mirror w yz) (hs_scalar_mirror w sx)
  exact ⟨x,y,z,i,j,k,l,half,hx,hy,hz,sx,yz,(first _ _ _).mpr ki,(first _ _ _).mpr (rev.1 kj),ij,
    (second _ _ _).mpr lk,(second _ _ _).mpr (rev.2 ll),kl,both⟩

#print axioms hs_equal_cubes
#print axioms hs_skew_cubes
#print axioms hs_inverse_flip
#print axioms hs_skew_cells
#print axioms hs_reflect_cells
#print axioms hs_orientation_test
#print axioms hs_exact_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

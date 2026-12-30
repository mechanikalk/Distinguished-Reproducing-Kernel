import ThermalObservability

/-! The first three replacements, including the first occurrence of the blank. -/

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C E F G H I J N R S T U V W Y Z : X}

/-- All first outputs have the form (1 − p)⁻³ with 4|p|² ≤ 1.
    The compact value already occurs on the matched partner diagonal.
    Every matched input has squared radius 1/2. -/
theorem thermal_first_disk (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hit : PairedOutputs Q e o K L (SameRow Q e) x) :
    ∃ B p a b c z, Aligned Q e B ∧ IntrinsicSum Q B p e ∧ ap_value Q e o p p a ∧
      IntrinsicSum Q a a b ∧ IntrinsicSum Q b b c ∧ RadialLe Q e o c e ∧
      hs_cube Q e o B z ∧ am_mul Q e o z x e := by
  have compact : ∀ {y z i}, SameRow Q e y → SameRow Q e z → K y z i → K e e i :=
    fun ey ez h => (kc _ _ _).mpr
      ((ac_move w (am_rev ey) (am_rev ez) am_refl).1 ((kc _ _ _).mp h))
  have partner : ∃ u v, MatchedRows Q e o K L (SameRow Q e) u ∧
      MatchedRows Q e o K L (SameRow Q e) v ∧ L u v x := by
    rcases hit with ⟨y,z,ey,ez,h⟩|h
    · obtain ⟨u,mu,ux⟩ := thermal_matched_row w kc lp (U':=SameRow Q e) (x:=e)
        am_refl (compact ey ez h)
      exact ⟨u,u,mu,mu,ux⟩
    exact h
  obtain ⟨r,m,t,rr,mt,_,tm,sphere⟩ :=
    thermal_pair_sphere w kc lp (U':=SameRow Q e) (x:=e) am_refl (ap_scalar w am_unit)
  have half := (ag_rows w am_refl
    (am_congr w (am_one_right w (ad_axis w tm)) tm am_refl am_refl) am_refl).mp mt
  obtain ⟨_,y,i,ey,yi,ri⟩ := sphere r rr
  have shell : ∀ {u}, MatchedRows Q e o K L (SameRow Q e) u → ap_value Q e o u u m := by
    rintro u ⟨_,s,j,es,sj,uj⟩
    have ij := (compact_entries w kc).2.1 e e i j (compact ey ey yi) (compact es es sj)
    have rj := (lp _ _ _).mpr ((ac_move w am_refl am_refl ij).2 ((lp _ _ _).mp ri))
    exact hs_single_diagonal w (.inr lp) ⟨j,rj,uj⟩ rr
  obtain ⟨u,v,mu,mv,uv⟩ := partner
  obtain ⟨B,z,shift,Bz,zx⟩ := partner_factor w mu.1 mv.1 ((lp _ _ _).mp uv)
  obtain ⟨p,n,pair,pn,en⟩ := (hs_affine w).mp shift
  obtain ⟨q,_,pq,qp,_⟩ := am_star_total w pair.1
  obtain ⟨a,prod,_⟩ := am_total w pair.1 q
  obtain ⟨j,mm,_⟩ := am_total w rr.1 m
  have le : RadialLe Q e o a j :=
    (rm_cauchy w (shell mu) (shell mv) pair (ap_swap w pair pq) mm prod).1
  have jj := ad_right w (an_group w) half mm mm am_one_left
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := add e e
  obtain ⟨b,aa⟩ := add a a
  obtain ⟨c,bb⟩ := add b b
  have nd := ro_add w (ro_unit w).1 (ro_unit w).1 two
  have bm := thermal_le_scale w nd le ((ri_double w two).mpr aa) ((ri_double w two).mpr jj)
  have ce := thermal_le_scale w nd bm ((ri_double w two).mpr bb) ((ri_double w two).mpr half)
  exact ⟨B,p,a,b,c,z,(cube_input w Bz).1,ro_back w en (an_swap w pn),
    hs_pair_product w qp prod,aa,bb,ce,Bz,zx⟩

/-- A cube root of −1 has trace at most one. Unless z is −1,
    k = z − 1 satisfies k² = −z, hence kz = −1 and k = −z*. -/
theorem thermal_blank_trace (w : rw_marked Q e o f M D P)
    (neg : IntrinsicSum Q e n o) (cube : hs_cube Q e o z n) :
    ∃ t s, am_star Q e o z t ∧ am_mul Q e o z t e ∧
      IntrinsicSum Q z t s ∧ RadialLe Q e o s e := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  have nn := sign_unit w neg
  obtain ⟨t,star,zt⟩ := sixth_norm w (z := z) ⟨n,cube,nn⟩
  rcases hs_row_cases w z n with eq|ne
  · obtain ⟨s,sum⟩ := g.reversible.toProbeSum.total z t
    have ns := (ag_rows w eq (am_star_congr w star (an_self w neg) eq) am_refl).mp sum
    have pos := (ro_unit w).1
    exact ⟨t,s,star,zt,sum,thermal_le_trans w ⟨e,pos,ro_back w ns (an_swap w neg)⟩
      (thermal_le_trans w ⟨e,pos,an_swap w neg⟩ ⟨e,pos,(zero e).1⟩)⟩
  have rz := ad_axis w zt
  have rn := ad_axis w nn
  obtain ⟨k,rk,zn,_⟩ := ah_sum w rz rn
  obtain ⟨p,zp,_⟩ := am_total w rz n
  have kk := hs_equal_cubes w cube ⟨e,nn,am_one_right w rn⟩ ne am_refl zn zp
  have ke := ro_back w zn (an_swap w neg)
  have pz := ag_distrib w (an_swap w neg) zp (am_one_right w rz) (am_zero_right w rz)
  have pk := az_rotate w pz zn (zero n).1
  obtain ⟨_,mul,_⟩ := am_total w rk z
  have kz := am_move w mul am_refl am_refl
    (g.single (ag_distrib w ke kk (am_one_right w rk) mul) pk)
  have nt := am_compose w kz zt (am_one_right w rk)
  have tk := ad_right w g neg am_one_left nt am_zero_left
  exact ⟨t,e,star,zt,ro_back w (an_swap w ke) (an_swap w tk),thermal_le_same w am_refl⟩

/-- Multiply the blank pairing by the conjugate of the second
    denominator cube. This gives x = −(C*)³, so (BC*)³ = −1. -/
theorem thermal_blank_product (w : rw_marked Q e o f M D P)
    (bx : hs_cube Q e o B u) (cy : hs_cube Q e o C v)
    (ux : am_mul Q e o u x e) (vy : am_mul Q e o v y e)
    (xy : ap_value Q e o x y n) (neg : IntrinsicSum Q e n o) :
    ∃ z t s, ap_value Q e o B C z ∧ am_star Q e o z t ∧ am_mul Q e o z t e ∧
      IntrinsicSum Q z t s ∧ RadialLe Q e o s e := by
  obtain ⟨i,bb,bi⟩ := bx
  obtain ⟨j,cc,cj⟩ := cy
  obtain ⟨a,ra,ca,_⟩ := am_star_total w (ad_axis w cc)
  obtain ⟨b,ab,rb⟩ := denominator_cube w ra
  obtain ⟨_,bn,_⟩ := am_total w rb n
  have vb := cube_adjoint w ca ⟨j,cc,cj⟩ ab
  have xn := am_move w bn am_refl am_refl
    (ap_unique w (aq_second w xy vb vy bn) (ap_scalar w (ad_axis w (am_reverse w ux))))
  have xb := am_compose w xn (sign_unit w neg) (am_one_right w rb)
  obtain ⟨_,prod,_⟩ := am_total w (ad_axis w ux) b
  have ub := am_move w prod am_refl am_refl (am_rev (am_assoc w ux xb am_one_left prod))
  obtain ⟨z,ba,_⟩ := am_total w (ad_axis w bb) a
  obtain ⟨t,s,trace⟩ := thermal_blank_trace w neg (hs_cube_product w ⟨i,bb,bi⟩ ab ba ub)
  exact ⟨z,t,s,hs_pair_product w (am_star_rev w ca) ba,trace⟩

/-- The mixed trace and the squared distance sum to the two diagonal values. -/
theorem thermal_blank_difference (w : rw_marked Q e o f M D P)
    (bc : ap_value Q e o B C z) (zt : am_star Q e o z t)
    (trace : IntrinsicSum Q z t s) (diff : IntrinsicSum Q C d B)
    (dd : ap_value Q e o d d a) (bb : ap_value Q e o B B b)
    (cc : ap_value Q e o C C c) (bcSum : IntrinsicSum Q b c r) :
    IntrinsicSum Q a s r :=
  an_swap w (plane_gap w bb cc diff dd bc (ap_swap w bc zt) bcSum trace)

/-- Rotating C to zC makes both mixed pairings with B equal to one.
    Thus |B−C|² = 1 + |B−zC|² + (1−s), where s = z + z*. -/
theorem thermal_blank_lower (w : rw_marked Q e o f M D P)
    (bc : ap_value Q e o B C z) (zt : am_star Q e o z t)
    (unit : am_mul Q e o z t e) (trace : IntrinsicSum Q z t s)
    (le : RadialLe Q e o s e) (diff : IntrinsicSum Q C d B)
    (dd : ap_value Q e o d d a) : RadialLe Q e o e a := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨b,bb,_⟩ := ap_total w B B
  obtain ⟨c,cc,_⟩ := ap_total w C C
  obtain ⟨u,sum⟩ := add b c
  have sa := an_swap w (thermal_blank_difference w bc zt trace diff dd bb cc sum)
  obtain ⟨V,zC,_⟩ := am_total w (am_star_axis w zt) C
  have vv := aq_norm w cc zC zt unit am_one_left
  have vb := ap_linear w (ap_swap w bc zt) zC unit
  obtain ⟨y,p,vy,yy,_⟩ := plane_distance w B V
  obtain ⟨m,two⟩ := add e e
  have mp := plane_gap w bb vv vy yy (ap_swap w vb am_star_one) vb sum two
  obtain ⟨r,ep⟩ := add e p
  obtain ⟨x,px,sx⟩ := le
  exact thermal_le_trans w ⟨p,ro_diag w yy,ep⟩
    ⟨x,px,az_difference w (az_rotate w two ep mp) sa sx⟩


/-- Order on squared radii is preserved by adding comparisons. -/
theorem thermal_blank_le_add (w : rw_marked Q e o f M D P)
    (ab : RadialLe Q e o a b) (cd : RadialLe Q e o c d)
    (ac : IntrinsicSum Q a c x) (bd : IntrinsicSum Q b d y) :
    RadialLe Q e o x y := by
  obtain ⟨u,pu,au⟩ := ab
  obtain ⟨v,pv,cv⟩ := cd
  obtain ⟨r,uv⟩ := (an_group w).reversible.toProbeSum.total u v
  exact ⟨r,ro_add w pu pv uv,raq_medial w au cv ac uv bd⟩

theorem thermal_blank_le_both (w : rw_marked Q e o f M D P)
    (ab : RadialLe Q e o a b) (ba : RadialLe Q e o b a) : SameRow Q a b := by
  obtain ⟨u,pu,au⟩ := ab
  exact (rc_add_zero w (thermal_gap_vanishes w au pu ba am_refl)).mp au

/-- |B+C|² = (|B|² + |C|²) + (⟨B,C⟩ + ⟨C,B⟩). -/
theorem thermal_blank_sum_norm (w : rw_marked Q e o f M D P)
    (bb : ap_value Q e o B B b) (cc : ap_value Q e o C C c)
    (bc : ap_value Q e o B C z) (cb : ap_value Q e o C B t)
    (row : IntrinsicSum Q B C x) (diag : IntrinsicSum Q b c r)
    (cross : IntrinsicSum Q z t s) (sum : IntrinsicSum Q r s m) :
    ap_value Q e o x x m := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,bt⟩ := add b t
  obtain ⟨j,cz⟩ := add c z
  exact ah_add_right w (ap_add w bb cb row bt) (ap_add w bc cc row (an_swap w cz))
    row (raq_medial w diag (an_swap w cross) bt cz sum)

/-- In the disk of radius 1/2 two points at squared distance at least one
    must be opposite endpoints of a diameter. Here p=1−B and q=1−C.
    Double the parallelogram identity to use the two given quarter bounds. -/
theorem thermal_blank_diameter (w : rw_marked Q e o f M D P)
    (pp : ap_value Q e o p p a) (aa : IntrinsicSum Q a a b)
    (bb : IntrinsicSum Q b b c) (ce : RadialLe Q e o c e)
    (qq : ap_value Q e o q q i) (ii : IntrinsicSum Q i i j)
    (jj : IntrinsicSum Q j j k) (ke : RadialLe Q e o k e)
    (diff : IntrinsicSum Q p d q) (dd : ap_value Q e o d d r)
    (lower : RadialLe Q e o e r) :
    SameRow Q r e ∧ IntrinsicSum Q p q o := by
  have g := an_group w
  have add := g.reversible.toProbeSum.total
  obtain ⟨s,ai⟩ := add a i
  obtain ⟨m,ss⟩ := add s s
  obtain ⟨n,mm⟩ := add m m
  obtain ⟨h,ee⟩ := add e e
  have bj := raq_medial w ai ai aa ii ss
  have ck := raq_medial w bj bj bb jj mm
  have high := thermal_blank_le_add w ce ke ck ee
  obtain ⟨u,pq,_⟩ := ap_total w p q
  obtain ⟨v,qp,_⟩ := ap_total w q p
  obtain ⟨t,uv⟩ := add u v
  obtain ⟨x,px⟩ := add p q
  obtain ⟨y,st⟩ := add s t
  have xx := thermal_blank_sum_norm w pp qq pq qp px ai uv st
  have tr := plane_gap w qq pp diff dd qp pq (an_swap w ai) (an_swap w uv)
  have yr := defect_assoc w st tr ss
  have rm : RadialLe Q e o r m := ⟨y,ro_diag w xx,an_swap w yr⟩
  have em := thermal_le_trans w lower rm
  have mn := thermal_blank_le_both w high (thermal_blank_le_add w em em ee mm)
  have me := ri_half_unique w mm ee mn
  have re := thermal_blank_le_both w (thermal_le_trans w rm (thermal_le_same w me)) lower
  have yo := thermal_gap_vanishes w (an_swap w yr) (ro_diag w xx)
    (thermal_le_same w (am_trans me (am_rev re))) am_refl
  exact ⟨re,(ag_rows w am_refl am_refl ((ah_anisotropic w xx).mp yo)).mp px⟩

/-- If B+C=2 and |B−C|²=1, then the mixed trace cannot be at most one:
    |B+C|² = |B−C|² + 2s would give 4 ≤ 3. -/
theorem thermal_blank_impossible (w : rw_marked Q e o f M D P)
    (bc : ap_value Q e o B C z) (zt : am_star Q e o z t)
    (trace : IntrinsicSum Q z t s) (le : RadialLe Q e o s e)
    (diff : IntrinsicSum Q C d B) (dd : ap_value Q e o d d e)
    (two : IntrinsicSum Q e e h) (sum : IntrinsicSum Q B C h) : False := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨b,bb,_⟩ := ap_total w B B
  obtain ⟨c,cc,_⟩ := ap_total w C C
  obtain ⟨r,diag⟩ := add b c
  have es := thermal_blank_difference w bc zt trace diff dd bb cc diag
  obtain ⟨j,rs⟩ := add r s
  have hh := thermal_blank_sum_norm w bb cc bc (ap_swap w bc zt) sum diag trace rs
  obtain ⟨k,he⟩ := add h e
  obtain ⟨m,hm⟩ := add h h
  have unit := ap_scalar w (am_unit (Q:=Q) (e:=e))
  have eh := ah_add_right w unit unit two two
  have jm := ap_unique w hh (ap_add w eh eh two hm)
  have rh := thermal_blank_le_add w (thermal_le_same w am_refl) le es two
  have jk := thermal_blank_le_add w rh le rs he
  have km := defect_assoc w he two hm
  exact ro_strict w (thermal_le_lt w jk ⟨e,ro_unit w,km⟩) jm

/-- Only the compact face could emit a blank. For first-stage inputs its
    two denominator shifts would be diameter endpoints with an impossible
    mixed trace. No restriction is placed on the ambient input rows. -/
theorem thermal_second_no_blank (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    let F := PairedOutputs Q e o K L
    ¬ F (F (SameRow Q e)) o := by
  intro F hit
  rcases hit with ⟨x,y,hx,hy,hit⟩|⟨u,v,mu,mv,hit⟩
  · obtain ⟨n,xy,l,j,en,ll,lj⟩ := (kc _ _ _).mp hit
    have neg := (ag_rows w am_refl am_refl
      ((hs_cube_zero w (r:=l) ⟨j,ll,lj⟩).mp am_refl)).mp en
    obtain ⟨B,p,_,_,_,_,_,bp,pp,aa,bb,ce,bx,ux⟩ := thermal_first_disk w kc lp hx
    obtain ⟨C,q,_,_,_,_,_,cq,qq,ii,jj,ke,cy,vy⟩ := thermal_first_disk w kc lp hy
    obtain ⟨z,t,s,bc,zt,unit,trace,le⟩ := thermal_blank_product w bx cy ux vy xy neg
    obtain ⟨d,r,cd,dd,_⟩ := plane_distance w B C
    have lower := thermal_blank_lower w bc zt unit trace le cd dd
    obtain ⟨re,pq⟩ := thermal_blank_diameter w pp aa bb ce qq ii jj ke
      (az_difference w bp cq cd) dd lower
    have add := (an_group w).reversible.toProbeSum.total
    obtain ⟨h,two⟩ := add e e
    obtain ⟨m,sum⟩ := add B C
    have mh := (rc_add_zero w am_refl).mp (raq_medial w bp cq sum pq two)
    exact thermal_blank_impossible w bc zt trace le cd (ap_compat w dd am_refl am_refl re)
      two ((ag_rows w am_refl am_refl mh).mp sum)
  obtain ⟨_,_,_,_,prod⟩ := partner_factor w mu.1 mv.1 ((lp _ _ _).mp hit)
  exact am_one_live w ((am_zero w prod).mpr (.inr am_refl))

/-- Theorem 8.4. One unit, origin, solution and replacement rule throughout.
    The three events are equivalent to containing the first, second and third
    stages respectively. The blank statements cover every representative. -/
theorem thermal_three_from_datum (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L,
    Origin Q o ∧ rax_solution Q e K L ∧
    let F := PairedOutputs Q e o K L
    let U₀ := SameRow Q e
    let U₁ := F U₀
    let U₂ := F U₁
    let U₃ := F U₂
    let separates := fun (U : X → Prop) => ∀ x y, Aligned Q e x → Aligned Q e y →
      (SameRow Q x y ↔ ∀ t, U t → SameCell K L x t y t)
    let result := ∃ i j h k l,
      IntrinsicSum Q e e i ∧ IntrinsicSum Q i e j ∧
      hs_cube Q e o i h ∧ IntrinsicSum Q h k o ∧ am_mul Q e o k l e ∧
      PairedAfter Q e o K L o U₀ ∧ PairedAfter Q e o K L e U₁ ∧
      PairedAfter Q e o K L i U₂ ∧ PairedAfter Q e o K L j U₃ ∧
      -- 8 is the first new probe. The two original reports coincide at e.
      ¬ separates U₀ ∧ separates U₁ ∧ U₁ h ∧
      -- The row −8 and a contact at −1/8 first occur together.
      ¬ U₀ k ∧ ¬ U₁ k ∧ U₂ k ∧ Q k l ∧
      ¬ (∃ x, U₀ x ∧ Q x l) ∧ ¬ (∃ x, U₁ x ∧ Q x l) ∧ (∃ x, U₂ x ∧ Q x l) ∧
      -- No blank at steps 0, 1 or 2. Every blank occurs at step 3.
      (∀ z, Origin Q z → ¬ U₀ z ∧ ¬ U₁ z ∧ ¬ U₂ z ∧ U₃ z) ∧
      -- Exact cutoffs, without comparing stage numbers.
      ∀ n U, PairedAfter Q e o K L n U →
        (separates U ↔ ∀ z, U₁ z → U z) ∧
        ((∃ x, U x ∧ Q x l) ↔ U k) ∧ (U k ↔ ∀ z, U₂ z → U z) ∧
        ∀ b, Origin Q b → (U b ↔ ∀ z, U₃ z → U z)
    result ∧ hs_member K L result := by
  obtain ⟨mark,all⟩ := polar_select given
  refine ⟨mark,?_⟩
  intro e ee
  have tables : ∃ K L, rax_solution Q e K L := ⟨_,_,(all e ee).1⟩
  obtain ⟨K,L,sol⟩ := tables
  obtain ⟨o,f,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,K,L,ra_origin w,sol,?_⟩
  intro F U₀ U₁ U₂ U₃ separates result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  obtain ⟨d,y,a,b,k,l,_,dy,yd,ne,dk,dl,yk,yl,_,_,_,_,kl,
    i,j,h,two,three,_,cube,hk⟩ := sight_collision w kc lp
  have A := (sight_cell w kc lp).mp (hs_value_cells w kc lp dy (ap_scalar w dy.1))
  have B := (sight_cell w kc lp).mp (hs_value_cells w kc lp yd (ap_scalar w yd.1))
  have same := (sight_cell w kc lp).mp
    ⟨⟨k,(A.1 k).mp dk,(B.1 k).mp yk⟩,l,(A.2 l).mp dl,(B.2 l).mp yl⟩
  obtain ⟨_,vh,gap,_,contact,_⟩ := thermal_exception_return w ee kc lp two cube hk kl
  have wk := (thermal_exception_reach w ee kc lp two cube hk).1
  have first : IntrinsicSum Q o e e := an_swap w ((rc_add_zero w am_refl).mpr am_refl)
  have base : PairedAfter Q e o K L o U₀ := fun _ start _ => start o am_refl
  have one : PairedAfter Q e o K L e U₁ :=
    fun _ start next => next o e _ (base _ start next) first
  have twice : PairedAfter Q e o K L i U₂ :=
    fun _ start next => next e i _ (one _ start next) two
  have third : PairedAfter Q e o K L j U₃ :=
    fun _ start next => next i j _ (twice _ start next) three
  have keep := (thermal_pair_keep w kc lp base).2
  have keep' := (thermal_pair_keep w kc lp one).2
  have probe {n : X} {U : X → Prop} (run : PairedAfter Q e o K L n U) :=
    (thermal_sight_stage w kc lp two three cube dy.1 yd.1 ne same run).2
  have initial : ¬ separates U₀ := by
    intro sep
    obtain ⟨t,et,nt⟩ := (probe base).1.mp ((probe base).2.2.mpr sep)
    exact nt et
  have mate := (thermal_mate_read w ee kc lp).mpr (.inl contact)
  have test {n : X} {U : X → Prop} (run : PairedAfter Q e o K L n U) :
      ((∃ x, U x ∧ Q x l) ↔ U k) ∧ (U k ↔ ∀ z, U₂ z → U z) := by
    obtain ⟨read,cut⟩ := thermal_stage_threshold w kc lp ee one gap wk mate run
    exact ⟨⟨fun ⟨x,ux,xl⟩ => read.mp ⟨x,ux,(thermal_mate_read w ee kc lp).mpr (.inl xl)⟩,
      fun uk => ⟨k,uk,contact⟩⟩,cut⟩
  have miss : ¬ U₂ o := thermal_second_no_blank w kc lp
  have blank (z : X) (oz : Origin Q z) : ¬ U₀ z ∧ ¬ U₁ z ∧ ¬ U₂ z ∧ U₃ z := by
    have zo := (am_is_zero w).mp oz
    have late : ¬ U₂ z := fun hz => miss (thermal_stage_names w kc lp twice hz zo)
    have early : ¬ U₁ z := fun hz => late (keep' z hz)
    exact ⟨fun hz => early (keep z hz),early,late,
      (thermal_pair_blank w ee kc lp (U':=U₀) am_refl).2 z (am_rev zo)⟩
  have missK : ¬ U₀ k := fun hit => gap (keep k hit)
  refine ⟨i,j,h,k,l,two,three,cube,hk,kl,base,one,twice,third,initial,
    (probe one).2.2.mp vh,vh,missK,gap,wk,contact,
    fun yes => missK ((test base).1.mp yes),fun yes => gap ((test one).1.mp yes),
    ⟨k,wk,contact⟩,blank,?_⟩
  intro n U run
  refine ⟨?_,(test run).1,(test run).2,?_⟩
  · refine ⟨?_,fun sub => (probe run).2.2.mp (sub h vh)⟩
    intro sep
    obtain ⟨t,ut,nt⟩ := (probe run).1.mp ((probe run).2.2.mpr sep)
    exact (thermal_paired_cut w kc lp base n U run).resolve_left (fun sub => nt (sub t ut))
  intro z oz
  obtain ⟨_,_,absent,hit⟩ := blank z oz
  exact ⟨fun uz => (thermal_paired_cut w kc lp twice n U run).resolve_left
    (fun sub => absent (sub z uz)),fun sub => sub z hit⟩

/-- The first occurrence is realized in the closed model as well. -/
theorem thermal_three_witness :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      let F := PairedOutputs Q e o K L
      let U₀ := SameRow Q e
      ∀ z, Origin Q z → ¬ U₀ z ∧ ¬ F U₀ z ∧ ¬ F (F U₀) z ∧ F (F (F U₀)) z := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,zero,tables,result,_⟩ := (thermal_three_from_datum (polar_recover sol ee)).2 e ee
  obtain ⟨_,_,_,_,_,_,_,_,_,_,stages⟩ := result
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,blank,_⟩ := stages
  exact ⟨X,Q,e,o,K,L,ee,zero,tables,blank⟩

#print axioms thermal_three_from_datum
#print axioms thermal_three_witness

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

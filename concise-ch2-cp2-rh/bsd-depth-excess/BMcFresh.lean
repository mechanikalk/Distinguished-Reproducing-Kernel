import BMcLift
import BMcSlice
import BMcColumn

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {E₀ : X → Prop}

/-- Remove the new prime from the old scans. Put back its first and
    second powers on disjoint indices before returning to s. -/
theorem bmc_fresh (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (fac : BBFactors Q e o G)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (hm : rc_count Q e o m)
    (hp : CountPrime Q e o p) (miss : ¬ CountDvd Q e o p s)
    (ps : am_mul Q e o p s g) (pt : am_mul Q e o p t a)
    (hr : rc_count Q e o r) (rp : IntrinsicSum Q r e p) (rm : am_mul Q e o r m b)
    (strong : BMcColumn Q e o G p) (old : BMcAt Q e o G g t m) :
    BMcAt Q e o G s a b := by
  obtain ⟨q,B₀,V₀,A₀,j,k,pp,prime,square,pb,av,qj,gain⟩ := strong r hr rp
  have hq := count_mul w hp.1 hp.1 pp
  have nq := aq_live w pp hp.2.1 hp.2.1
  have hk := count_add w hq (count_add w (count_mul w hp.1 prime.1 pb) square.1 av) qj
  intro x i n l u v z hx ax ii hl cover src dst vv
  obtain ⟨y,hy,tx⟩ := cd_mul w ht hx
  obtain ⟨d,hd,yy⟩ := cd_mul w hy hy
  have py := bhc_assoc w pt tx ax
  have qd := aq_quad w py py pp yy ii
  have dn := be_mono w hd (be_pos w hq nq) (am_one_right w (cd_axis w hd))
    (aq_comm w qd (cd_axis w hd))
  have xi := be_mono w hx (be_pos w (count_mul w hp.1 ht pt) (aq_live w pt hp.2.1 nt))
    (am_one_right w (cd_axis w hx)) (aq_comm w ax (cd_axis w hx))
  have xn := within_trans w xi (count_square_bound w (count_mul w hp.1 hy py) ii)
  have hg := count_mul w hp.1 hs ps
  have ng := aq_live w ps hp.2.1 ns
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨U₀,src'⟩ := bo_exists w (bnp_part w (bsp_rough_data w (ba_ones w) hg ng) hl)
    (rc_null am_refl) hx
  obtain ⟨V',dst'⟩ := bo_exists w (bnp_part w (bsp_rough_data w (bmag_size_data w data) hg ng) hl)
    (rc_null am_refl) hd
  obtain ⟨Z',ww⟩ := plus V' V'
  have prev := old x y d l U₀ V' Z' hx tx yy hl
    (fun _ ha na ad => cover _ ha na (within_trans w ad dn)) src' dst' ww
  have hu := (biv_seen w src (fun _ _ _ _ _ => bnp_count w)).1
  have hv := (biv_seen w dst (fun _ _ _ _ _ => bnp_count w)).1
  have hu' := (biv_seen w src' (fun _ _ _ _ _ => bnp_count w)).1
  have hv' := (biv_seen w dst' (fun _ _ _ _ _ => bnp_count w)).1
  have hz := count_add w hv hv vv
  have hz' := count_add w hv' hv' ww
  refine bmc_lift w ht hm hr hp.1 hp.2.1 hk hq nq hu hz hu' hz' ?_ ?_ prev gain pt rm
  · obtain ⟨_,_,_,P',_,_,_,_,_,_,bu,pU,pu,add⟩ := bmd_ones_floor w hs ns hp ps miss hl hx
      (fun _ ha na ix => cover _ ha na (within_trans w ix xn)) src src'
    obtain ⟨R₀,_,ru⟩ := cd_mul w hr hu
    have add' := ad_right w (an_group w) rp ru am_one_left pu
    obtain ⟨_,last⟩ := plus P' u
    exact ⟨R₀,P',ru,pU,be_skip w add' last (bds_harmonic_add w (bo_inside w) bu add last)⟩
  · obtain ⟨_,_,kw⟩ := cd_mul w hk hv'
    obtain ⟨_,_,qv⟩ := cd_mul w hq hv
    have le := bmc_slice w data fac hs ns hp ps miss hl hd cover pp qd
      prime square pb av qj dst dst' kw qv
    obtain ⟨c,_,kZ⟩ := cd_mul w hk hz'
    obtain ⟨j',_,qz⟩ := cd_mul w hq hz
    exact ⟨c,j',kZ,qz,bds_harmonic_add w le le (ag_distrib w ww kw kw kZ)
      (ag_distrib w vv qv qv qz)⟩

#print axioms bmc_fresh
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

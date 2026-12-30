import BMcStage
import BMcStep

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
variable {G : X → X → Prop} {g h : X}

/-- A cleared harmonic comparison with factor 16tk forces a raw
    prefix of at least kn beyond any prescribed starting point. -/
theorem bmc_witness (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G)
    (pos : ∀ i a, rc_count Q e o i → ¬ SameRow Q i o → G i a → rc_count Q e o a)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (two : IntrinsicSum Q e e p) (four : am_mul Q e o p p q)
    (qt : am_mul Q e o q t g) (qg : am_mul Q e o q g h) (hk' : am_mul Q e o h k a)
    (scale : BMcCover Q e o s t a G) (hb : rc_count Q e o b) :
    ∃ n u v, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧
      BOScan Q e o G o n u ∧ am_mul Q e o k n v ∧ Within Q e o v u := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hp := rc_succ (count_one w) two
  have hq := count_mul w hp hp four
  have nq := aq_live w four (ri_two_live w two) (ri_two_live w two)
  have ha := count_mul w (count_mul w hq (count_mul w hq ht qt) qg) hk hk'
  have na := aq_live w hk' (aq_live w qg nq (aq_live w qt nq nt)) nk
  obtain ⟨c,hc,start⟩ := bmc_start w data pos hs ns ht ha na hq qt hb
  obtain ⟨j,cj⟩ := plus c e
  let Hit := ∃ n u v, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧
    BOScan Q e o G o n u ∧ am_mul Q e o k n v ∧ Within Q e o v u
  have seed : Hit ∨ BMcStage Q e o s t a q c b j G := by
    refine rc_induct (rc_succ hc cj) (fun i => Hit ∨ BMcStage Q e o s t a q c b i G)
      (fun i io => .inr (start i io)) ?_
    intro i i' hi choice ii'
    rcases choice with done|⟨x,d,m,hx,nx,bm,sx,dd,prev⟩
    · exact .inl done
    obtain ⟨hm,nm,_⟩ := bmag_bounds w hs ns hx nx sx dd
    obtain ⟨y,xx⟩ := plus x x
    have hy := count_add w hx hx xx
    have ny := aq_live w ((ri_double w two).mpr xx) (ri_two_live w two) nx
    obtain ⟨z,hz,sy⟩ := cd_mul w hs hy
    obtain ⟨n,hn,zz⟩ := cd_mul w hz hz
    obtain ⟨_,nn,yn⟩ := bmag_bounds w hs ns hy ny sy zz
    have qm := bmag_double w two four hx hs xx sx sy dd zz
    have mn := divisor_within w hm nn ⟨q,hq,aq_comm w qm (cd_axis w hm)⟩
    have bn := within_trans w bm mn
    obtain ⟨u,raw⟩ := bo_exists w data (rc_null am_refl) hn
    have hu := (biv_seen w raw (fun i z hi ni _ => pos i z hi ni)).1
    obtain ⟨v,hv,kn⟩ := cd_mul w hk hn
    obtain ⟨δ,hδ,uv|vu⟩ := rc_distance w hu hv
    case inr => exact .inl ⟨n,u,v,hn,nn,bn,raw,kn,δ,hδ,vu⟩
    refine .inr ⟨y,z,n,hy,ny,bn,sy,zz,?_⟩
    intro l r U V L U' hl cover tl src dst al au
    have hr := count_mul w ht hl tl
    obtain ⟨u',old⟩ := bo_exists w (bnp_part w (ba_ones w) hl) (rc_null am_refl) hx
    obtain ⟨v',first⟩ := bo_exists w (bnp_part w data hr) (rc_null am_refl) hm
    obtain ⟨z',az,_⟩ := am_total w (cd_axis w ha) u'
    have lead := prev l r u' v' L z' hl (fun i hi ni im =>
      cover i hi ni (within_trans w im mn)) tl old first al az
    exact bmc_step w data pos ht hk two four qt qg hk' hx nx xx hm nm qm raw kn
      ⟨δ,hδ,uv⟩ hl cover tl yn old src first dst al az au hi ii' lead
  rcases seed with done|⟨x,i,m,hx,nx,_,sx,ii,end'⟩
  · exact done
  have hm := (bmag_bounds w hs ns hx nx sx ii).1
  obtain ⟨l,hl,nl,cover⟩ := count_common_multiple w hm
  obtain ⟨r,hr,tl⟩ := cd_mul w ht hl
  obtain ⟨u,src⟩ := bo_exists w (bnp_part w (ba_ones w) hl) (rc_null am_refl) hx
  obtain ⟨v,dst⟩ := bo_exists w (bnp_part w data hr) (rc_null am_refl) hm
  obtain ⟨l',hl',al⟩ := cd_mul w ha hl
  obtain ⟨u',au,_⟩ := am_total w (cd_axis w ha) u
  exact (bmag_stop w hq hl' (aq_live w al na nl) hc cj
    (end' l r u v l' u' hl cover tl src dst al au)
    (scale x i m l r u v hx nx sx ii hl cover tl src dst u' au)).elim

#print axioms bmc_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

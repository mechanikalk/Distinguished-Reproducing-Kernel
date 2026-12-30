import BObReturn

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

/-- In the doubling argument of bmag_obstruction, keep the first
    endpoint at which the linear comparison succeeds. This produces
    an actual late witness at a fixed magnification. -/
theorem bcl_witness (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (pos : ∀ i a, rc_count Q e o i → ¬ SameRow Q i o → G i a → rc_count Q e o a)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (scale : BMagCover Q e o s G)
    (two : IntrinsicSum Q e e p) (four : am_mul Q e o p p q)
    (qs : am_mul Q e o q s g) (qg : am_mul Q e o q g k)
    (hb : rc_count Q e o b) :
    ∃ n u v, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧
      BOScan Q e o G o n u ∧ am_mul Q e o k u v ∧ Within Q e o n v := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hp := rc_succ (count_one w) two
  have hq := count_mul w hp hp four
  have hk := count_mul w hq (count_mul w hq hs qs) qg
  obtain ⟨c,hc,start⟩ := bmag_start w data pos hs ns hq qs hb
  obtain ⟨j,cj⟩ := plus c e
  let Hit := ∃ n u v, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧
    BOScan Q e o G o n u ∧ am_mul Q e o k u v ∧ Within Q e o n v
  have seed : Hit ∨ BMagStage Q e o s q c b j G := by
    refine rc_induct (rc_succ hc cj) (fun i => Hit ∨ BMagStage Q e o s q c b i G)
      (fun i io => .inr (start i io)) ?_
    intro a t ha choice at'
    rcases choice with done|⟨x,i,m,hx,nx,bm,sx,ii,prev⟩
    · exact .inl done
    obtain ⟨hm,nm,_⟩ := bmag_bounds w hs ns hx nx sx ii
    obtain ⟨y,xx⟩ := plus x x
    have hy := count_add w hx hx xx
    have ny := aq_live w ((ri_double w two).mpr xx) (ri_two_live w two) nx
    obtain ⟨z,hz,sy⟩ := cd_mul w hs hy
    obtain ⟨n,hn,zz⟩ := cd_mul w hz hz
    obtain ⟨_,nn,yn⟩ := bmag_bounds w hs ns hy ny sy zz
    have qm := bmag_double w two four hx hs xx sx sy ii zz
    have mn := divisor_within w hm nn ⟨q,hq,aq_comm w qm (cd_axis w hm)⟩
    have bn := within_trans w bm mn
    obtain ⟨d,raw⟩ := bo_exists w data (rc_null am_refl) hn
    have hd := (biv_seen w raw (fun i z hi ni _ => pos i z hi ni)).1
    obtain ⟨h,hh,kd⟩ := cd_mul w hk hd
    obtain ⟨δ,hδ,un|uh⟩ := rc_distance w hh hn
    case inr => exact .inl ⟨n,d,h,hn,nn,bn,raw,kd,δ,hδ,uh⟩
    refine .inr ⟨y,z,n,hy,ny,bn,sy,zz,?_⟩
    intro l r u v hl cover sl src dst
    have hr := count_mul w hs hl sl
    have hh := bnp_part w (ba_ones w) hl
    have hv := bnp_part w data hr
    obtain ⟨u',old⟩ := bo_exists w hh (rc_null am_refl) hx
    obtain ⟨v',first⟩ := bo_exists w hv (rc_null am_refl) hm
    have lead := prev l r u' v' hl (fun i hi ni im =>
      cover i hi ni (within_trans w im mn)) sl old first
    obtain ⟨left,right⟩ := bmag_clears w hs sl cover yn
    obtain ⟨_,_,_,_,_,_,_,du,dv,qd,qc,ll,rz,tl⟩ := bmag_step w data pos hh hv
      hl hr hs ns (bmag_ones w hl left) (bmag_rule w data pos hr right)
      two four qs qg sl hx nx xx hm nm qm raw kd ⟨δ,hδ,un⟩
      old src first dst
    exact bmag_grow w hq hl ha at'
      (biv_seen w src (fun _ _ _ _ _ hit => bnp_count w hit)).1
      (biv_seen w dst (fun _ _ _ _ _ hit => bnp_count w hit)).1 lead du dv qd qc ll rz tl
  rcases seed with done|⟨x,i,m,hx,nx,_,sx,ii,end'⟩
  · exact done
  have hm := (bmag_bounds w hs ns hx nx sx ii).1
  obtain ⟨l,hl,nl,cover⟩ := count_common_multiple w hm
  obtain ⟨r,hr,sl⟩ := cd_mul w hs hl
  obtain ⟨u,src⟩ := bo_exists w (bnp_part w (ba_ones w) hl) (rc_null am_refl) hx
  obtain ⟨v,dst⟩ := bo_exists w (bnp_part w data hr) (rc_null am_refl) hm
  exact (bmag_stop w hq hl nl hc cj (end' l r u v hl cover sl src dst)
    (scale x i m l r u v hx nx sx ii hl cover sl src dst)).elim

#print axioms bcl_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

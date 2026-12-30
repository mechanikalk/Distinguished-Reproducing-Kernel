import BWsLower
import BWsGap
import BWsCancel
import BWsChoose
import BWsUpper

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

/-- At this very depth a fading reading contributes a half unit
    on negative prime powers even after the fixed exclusion. -/
theorem bws_hit (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (fac : BBFactors Q e o F)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (scale : BMagCover Q e o s (BSmSize Q e o (BSpRough Q e o t F)))
    (two : IntrinsicSum Q e e p) (thin : BOThin Q e o (BSpRough Q e o t F)) :
    BWsHit Q e o (BSpRough Q e o t F) p := by
  have plus := (an_group w).reversible.toProbeSum.total
  have src := bsp_rough_data w data ht nt
  have hp := rc_succ (count_one w) two
  obtain ⟨q,four⟩ := plus p p
  have hq := count_add w hp hp four
  obtain ⟨d,hd,ss⟩ := cd_mul w hs hs
  obtain ⟨a,dd⟩ := plus d d
  obtain ⟨b,aa⟩ := plus a a
  obtain ⟨j,bj⟩ := plus b e
  obtain ⟨k,jk⟩ := plus j e
  have ha := count_add w hd hd dd
  have hj := rc_succ (count_add w ha ha aa) bj
  obtain ⟨g,hg,ks⟩ := cd_mul w (rc_succ hj jk) hs
  obtain ⟨u,gg⟩ := plus g g
  obtain ⟨v,hv,uq⟩ := cd_mul w (count_add w hg hg gg) hq
  have np := ri_two_live w two
  have ng := aq_live w ks (roc_live w hj jk) ns
  have nv := aq_live w uq (aq_live w ((ri_double w two).mpr gg) np ng)
    (aq_live w ((ri_double w two).mpr four) np np)
  obtain ⟨c,B,hc,hB,high⟩ := bws_upper w src thin hv nv
  obtain ⟨x,hx,nx,Bx,pay⟩ := bws_choose w hB hc
  obtain ⟨i,hi,sx⟩ := cd_mul w hs hx
  obtain ⟨m,_,ii⟩ := cd_mul w hi hi
  obtain ⟨hm,nm,xm⟩ := bmag_bounds w hs ns hx nx sx ii
  obtain ⟨n,mn⟩ := plus m m
  have hn := count_add w hm hm mn
  have nn := aq_live w ((ri_double w two).mpr mn) np nm
  have lim : Within Q e o m n := ⟨m,hm,mn⟩
  have Bn := within_trans w Bx (within_trans w xm lim)
  obtain ⟨l,r,hl,nl,cover,sl,hr,nr,all,triples⟩ := bws_clear w hs ns hn
  have mc : BACovers Q e o m l := fun _ hd nd dm => cover _ hd nd (within_trans w dm lim)
  have xc : BACovers Q e o x l := fun _ hd nd dx => mc _ hd nd (within_trans w dx xm)
  obtain ⟨U,left⟩ := bo_exists w (bnp_part w (ba_ones w) hl) (rc_null am_refl) hx
  obtain ⟨hU,nU⟩ := bws_live w hx nx hl nl left
  obtain ⟨V,right⟩ := bo_exists w (bnp_part w (ba_ones w) hr) (rc_null am_refl) hn
  have hV := (biv_seen w right (fun _ _ _ _ _ => bnp_count w)).1
  obtain ⟨W,size⟩ := bo_exists w (bnp_part w (bmag_size_data w src) hr) (rc_null am_refl) hm
  have UW := scale x i m l r U W hx nx sx ii hl mc sl left size
  obtain ⟨A,mean⟩ := bcn_average_read w src hn all
  obtain ⟨R,_,mU⟩ := cd_mul w hm hU
  obtain ⟨Y,qA,_⟩ := am_total w (cd_axis w hq) A
  rcases bws_lower w data one fac ht nt hm mn hr nr all two four size hU UW mean mU qA with
    hit|⟨hA,low⟩
  · exact hit
  obtain ⟨y,_,cl⟩ := cd_mul w hc hl
  obtain ⟨z,hz,cr⟩ := cd_mul w hc hr
  obtain ⟨h,_,gU⟩ := cd_mul w hg hU
  obtain ⟨J,Vz⟩ := plus V z
  have hJ := count_add w hV hz Vz
  obtain ⟨Z,_,nJ⟩ := cd_mul w hn hJ
  obtain ⟨D',_,vA⟩ := cd_mul w hv hA
  have stop := bws_gap w hs ns hx nx sx ii mn hl nl sl xc all left right ss dd aa bj jk ks
    hU nU gU cl (pay l U y hl xc left cl) cr Vz
  have small := high n r V A z J Z hn nn Bn hr all triples right mean cr Vz nJ D' vA
  exact (stop (bws_cancel w hg gg uq hm nm mn hU gU hJ mU qA vA nJ low small)).elim

#print axioms bws_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

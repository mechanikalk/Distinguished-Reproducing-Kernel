import BYnForce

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- A one-sided test. Opposite signs may use different products and
    different corrections. The product has to fit inside the endpoint.
    The threshold for its length is specified after that endpoint. -/
def BYnSide (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) (i t : X) : Prop :=
  ∀ l, rc_count Q e o l → ¬ SameRow Q l o →
    ∃ b, rc_count Q e o b ∧ ∀ n a p, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o b n → rc_count Q e o a → (SameRow Q p l ∨ IntrinsicSum Q p l o) →
      ∃ j u I y z x v g, BRcProduct Q e o t j u ∧ ¬ SameRow Q j o ∧ Within Q e o u n ∧
        BYnRange Q e o a j u n ∧
        BORepeat Q e o (BFsKeep Q o (fun v => ¬ CountDvd Q e o u v) F) i I ∧
        BOTotal Q e o I n y ∧ BYmError Q e o G i n z ∧ IntrinsicSum Q x z y ∧
        am_mul Q e o p x v ∧ am_mul Q e o n n g ∧ Within Q e o v g

/-- A common-sign witness is incompatible with the one-sided test,
    without deciding whether any other product satisfies that test. -/
theorem byn_down (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (force : BYnForce Q e o F G i t s) (side : BYnSide Q e o F G i t) : BOThin Q e o G := by
  refine (be_after w).mpr ?_
  intro m hm nm
  obtain ⟨k,hk,sm⟩ := cd_mul w hs hm
  obtain ⟨v,hv,sk⟩ := cd_mul w hs hk
  obtain ⟨l,vv⟩ := (an_group w).reversible.toProbeSum.total v v
  have nv := aq_live w sk ns (aq_live w sm ns nm)
  have nl := (ro_rise w (roc_nonnegative w hv) ⟨roc_nonnegative w hv,nv⟩ vv).2
  obtain ⟨b,hb,test⟩ := side l (count_add w hv hv vv) nl
  obtain ⟨a,c,ha,hc,late⟩ := force m k v l hm nm sm sk vv b hb
  refine ⟨c,hc,?_⟩
  intro n x hn nn cn obs
  rcases late n x hn nn cn obs with ok|⟨q,hq,nq,bq,_,p,_,sign,_,_,all⟩
  · exact ok
  obtain ⟨j,u,I,y,z,x',v',g,prod,nj,uq,range,rest,read,err,xz,px,sq,le⟩ :=
    test q a p hq nq bq ha sign
  exact (read_no_back w (all j u I y prod nj uq range rest read x' z v' g err xz px sq) le).elim

theorem byn_side (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (gap : BRcGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (force : BYnForce Q e o (BUCoeff Q e o A B h) G i t s) :
    BOFades Q e o (BUCoeff Q e o A B h) i ↔ BYnSide Q e o (BUCoeff Q e o A B h) G i t := by
  have src := bu_data w (bu_law w hA hB hh)
  obtain ⟨hi,data⟩ := bo_layer w src path
  refine (bfs_thin w src path).trans ⟨?_,byn_down w (rc_succ hd ds) (roc_live w hd ds) force⟩
  intro thin l hl nl
  obtain ⟨b,c,hb,hc,both⟩ := brc_forward w hA hB hh hd nd ds gap path thin hl nl
  obtain ⟨u,hp,pt,_⟩ := bce_prime w ht nt (count_one w)
  have hu := hp.1
  have prod := (brc_power w hp pt (rpow_one w (cd_axis w hu))).2 (am_one_live w)
  obtain ⟨x,hx,uu⟩ := cd_mul w hu hu
  obtain ⟨y,hy,xu⟩ := cd_mul w hx hu
  obtain ⟨z,hz,xc⟩ := cd_mul w hx hc
  obtain ⟨l',hl',first⟩ := bb_middle_after w hb hu
  obtain ⟨m,hm,second⟩ := bb_middle_after w hy hz
  obtain ⟨g,hg,last⟩ := bb_middle_after w hl' hm
  obtain ⟨I,rest⟩ := bo_supply (F:=BFsKeep Q o (fun v => ¬ CountDvd Q e o u v)
    (BUCoeff Q e o A B h)) hi
  have out := (bo_layer w (bfs_keep w src (bfs_neg (bic_test w hu))) rest).2
  refine ⟨g,hg,?_⟩
  intro n a p hn nn gn _ sign
  obtain ⟨ln,mn,_⟩ := last n gn
  obtain ⟨bn,un,_⟩ := first n ln
  obtain ⟨yn,zn,_⟩ := second n mn
  obtain ⟨v,obs⟩ := (bo_sum_data w (bo_sum_data w out)).1 n hn nn
  have ok := (both e u n prod (am_one_live w) hn nn bn (.inl (brc_window w hn uu xc zn))).2 I v rest obs
  have box : Box Q e o p l := by
    rcases sign with eq|neg
    · exact ⟨l,hl,bo_inside w,.inl eq⟩
    exact ⟨l,hl,bo_inside w,.inr (an_swap w neg)⟩
  obtain ⟨v',pv,_⟩ := am_total w (bx_box_axis w box) v
  obtain ⟨s',_,sq⟩ := cd_mul w hn hn
  exact ⟨e,u,I,v,o,v,v',s',prod,am_one_live w,un,.inl ⟨x,y,uu,xu,yn⟩,rest,obs,
    bym_zero w data hi hn,(rc_add_zero w am_refl).mpr am_refl,pv,sq,
    byn_bound w sign ok pv sq am_one_left⟩

#print axioms BYnSide
#print axioms byn_down
#print axioms byn_side
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

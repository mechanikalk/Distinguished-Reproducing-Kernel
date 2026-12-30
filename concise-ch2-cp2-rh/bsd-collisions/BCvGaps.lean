import BOpReturn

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

/-- Every late endpoint has a nearby earlier reading at the required scale.
    The distance bound may depend on the scale. -/
def BCvGaps (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
    ∃ l b, rc_count Q e o l ∧ rc_count Q e o b ∧
      ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
        ∃ i j, rc_count Q e o i ∧ ¬ SameRow Q i o ∧ rc_count Q e o j ∧ Within Q e o j l ∧
          IntrinsicSum Q i j n ∧ ∀ u y z, BOTotal Q e o G i u → am_mul Q e o m u y →
            am_mul Q e o i i z → Box Q e o y z

/-- Charge the first reading L copies of the final square. Each further
    increment costs at most one copy, all at the same scale p. -/
theorem bcv_gaps_walk (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hp : rc_count Q e o p) (hL : rc_count Q e o l)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (hj : rc_count Q e o j) (hn : rc_count Q e o n) (ij : IntrinsicSum Q i j n)
    (sq : am_mul Q e o n n z) (first : ∀ v t s, BOTotal Q e o G i v → am_mul Q e o p v t →
      am_mul Q e o l z s → Box Q e o t s)
    (step : ∀ x v t, rc_count Q e o x → ¬ SameRow Q x o → Within Q e o i x → Within Q e o x n →
      BOScan Q e o G o x v → am_mul Q e o p v t → Box Q e o t z)
    (read : BOTotal Q e o G n u) (pu : am_mul Q e o p u y) (lj : IntrinsicSum Q l j r)
    (rz : am_mul Q e o r z s) : Box Q e o y s := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have rows := bo_sum_data w data
  have hz := count_mul w hn hn sq
  refine rc_induct hj (fun k => ∀ x v t r s, IntrinsicSum Q i k x → Within Q e o x n →
    BOTotal Q e o G x v → am_mul Q e o p v t → IntrinsicSum Q l k r →
    am_mul Q e o r z s → Box Q e o t s) ?_ ?_ n u y r s ij (bo_inside w) read pu lj rz
  · intro k ko x v t r s ik _ obs pv lk rs
    obtain ⟨V,old⟩ := (bo_sum_data w rows).1 i hi ni
    have Vv := (bo_sum_data w rows).2.2 i x V v hi ni ((rc_add_zero w ko).mp ik) old obs
    exact first V t s old (am_move w pv am_refl (am_rev Vv) am_refl)
      (am_move w rs (am_rev ((rc_add_zero w ko).mp lk)) am_refl am_refl)
  intro k q hk ih kq x v t r s iq xn obs pv lq rs
  obtain ⟨a,ik⟩ := plus i k
  have ha := count_add w hi hk ik
  have ax := defect_assoc w ik kq iq
  have hx := rc_succ ha ax
  obtain ⟨b,lk⟩ := plus l k
  obtain ⟨d,_,bz⟩ := cd_mul w (count_add w hL hk lk) hz
  obtain ⟨A,old⟩ := bo_exists w rows (rc_null am_refl) ha
  obtain ⟨B,inc⟩ := bo_exists w data (rc_null am_refl) hx
  obtain ⟨U,pA,_⟩ := am_total w (cd_axis w hp) A
  obtain ⟨W,pB,_⟩ := am_total w (cd_axis w hp) B
  have prev := ih a A U b d ik (within_trans w ⟨e,count_one w,ax⟩ xn) old pA lk bz
  have add := step x B W hx (roc_live w ha ax) ⟨q,rc_succ hk kq,iq⟩ xn inc pB
  exact be_plus w prev add (ag_distrib w (bk_next w rows ha ax old inc obs) pA pB pv)
    (ad_right w grp (defect_assoc w lk kq lq) bz am_one_left rs)

/-- Once the first sums are small, the bounded gaps between successful
    double-total tests can be filled without changing the limiting test. -/
theorem bcv_gaps (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (small : BCrSmall Q e o G) : BOThin Q e o G ↔ BCvGaps Q e o G := by
  constructor
  · intro thin m hm nm
    obtain ⟨b,hb,all⟩ := thin m hm nm
    exact ⟨o,b,rc_null am_refl,hb,fun n hn nn bn =>
      ⟨n,o,hn,nn,rc_null am_refl,bo_inside w,(rc_add_zero w am_refl).mpr am_refl,
        fun u y z => all n u y z hn nn bn⟩⟩
  intro gaps m hm nm
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨q,two⟩ := plus e e
  obtain ⟨k,hk,qm⟩ := cd_mul w (rc_succ (count_one w) two) hm
  have nk := aq_live w qm (ri_two_live w two) nm
  obtain ⟨l,b,hl,hb,near⟩ := gaps k hk nk
  obtain ⟨L,lL⟩ := plus l e
  have hL := rc_succ hl lL
  have nL := roc_live w hl lL
  obtain ⟨p,hp,Lk⟩ := cd_mul w hL hk
  obtain ⟨a,ha,late⟩ := small p hp (aq_live w Lk nL nk)
  obtain ⟨d,al⟩ := plus a l
  obtain ⟨c,hc,after⟩ := bb_middle_after w hb (count_add w ha hl al)
  refine ⟨c,hc,?_⟩
  intro n u y z hn nn cn read mu sq
  obtain ⟨bn,dn,_⟩ := after n cn
  obtain ⟨i,j,hi,ni,hj,jl,ij,hit⟩ := near n hn nn bn
  obtain ⟨g,aj⟩ := plus a j
  have ai := be_skip w aj ij (within_trans w (bds_harmonic_add w (bo_inside w) jl aj al) dn)
  have hz := count_mul w hn hn sq
  have hu := bo_signed w (bo_sum_data w data) read
  obtain ⟨v,ku,_⟩ := am_total w (cd_axis w hk) u
  obtain ⟨t,pu,_⟩ := am_total w (cd_axis w hp) u
  obtain ⟨r,Lj⟩ := plus L j
  obtain ⟨s,_,rz⟩ := cd_mul w (count_add w hL hj Lj) hz
  have walk : Box Q e o t s := by
    refine bcv_gaps_walk w data hp hL hi ni hj hn ij sq ?_ ?_ read pu Lj rz
    · intro V T S old pV Lz
      obtain ⟨W,kV,_⟩ := am_total w (cd_axis w hk) V
      obtain ⟨Z,_,ii⟩ := cd_mul w hi hi
      exact bq_box_mul w (be_self w hL)
        (be_extent w (be_both w hi hn ⟨j,hj,ij⟩ ii sq) (hit V W Z old kV ii))
        (bhc_assoc w Lk kV pV) Lz
    intro x V T hx nx ix xn inc pV
    obtain ⟨X',_,xx⟩ := cd_mul w hx hx
    exact be_extent w (be_both w hx hn xn xx sq)
      (late x V T X' hx nx (within_trans w ai ix) inc pV xx)
  refine bb_middle_half w two hm qm hu hz mu ku ?_
  intro Z zz
  obtain ⟨S,_,LZ⟩ := cd_mul w hL (count_add w hz hz zz)
  obtain ⟨Y,_,Lz⟩ := cd_mul w hL hz
  obtain ⟨J,_,jz⟩ := cd_mul w hj hz
  have jL := within_trans w jl ⟨e,count_one w,lL⟩
  have JY := be_mono w hz jL (aq_comm w jz (cd_axis w hz)) (aq_comm w Lz (cd_axis w hz))
  exact be_drop w hL nL (count_add w hz hz zz) (whole_mul w (.inl hk) hu ku)
    (bhc_assoc w Lk ku pu) LZ (be_extent w (bds_harmonic_add w (bo_inside w) JY
      (ad_right w (an_group w) Lj Lz jz rz) (ag_distrib w zz Lz Lz LZ)) walk)

/-- At each scale it suffices to control one whole arithmetic progression. -/
theorem bcv_class (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (small : BCrSmall Q e o G) :
    BOThin Q e o G ↔ (∀ l, rc_count Q e o l → ¬ SameRow Q l o →
      ∃ a u, rc_count Q e o a ∧ rc_count Q e o u ∧ ¬ SameRow Q u o ∧
        ∃ b, rc_count Q e o b ∧ ∀ x v y s, rc_count Q e o x → ¬ SameRow Q x o →
          Within Q e o b x → CongruentCount Q e o u x a → BOTotal Q e o G x v →
          am_mul Q e o l v y → am_mul Q e o x x s → Box Q e o y s) := by
  constructor
  · intro thin l hl nl
    obtain ⟨b,hb,all⟩ := thin l hl nl
    exact ⟨l,l,hl,hl,nl,b,hb,fun x v y s hx nx bx _ => all x v y s hx nx bx⟩
  intro along
  apply (bcv_gaps w data small).mpr
  intro l hl nl
  obtain ⟨a,u,ha,hu,nu,b,hb,all⟩ := along l hl nl
  obtain ⟨c,hc,cover⟩ := bop_cover w ha hu nu hb
  refine ⟨u,c,hu,hc,?_⟩
  intro n hn _ cn
  obtain ⟨i,j,_,hi,ni,bi,ia,hj,ju,ij,_⟩ := cover n hn cn
  exact ⟨i,j,hi,ni,hj,ju,ij,fun v y s => all i v y s hi ni bi ia⟩

#print axioms BCvGaps
#print axioms bcv_gaps_walk
#print axioms bcv_gaps
#print axioms bcv_class
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

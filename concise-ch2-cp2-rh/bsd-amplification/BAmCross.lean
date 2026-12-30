import BOrReturn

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

/-- In two scans with a common quotient the full prime multipliers
    cancel the double total. This estimate is uniform in both spacings
    and both remainders. It includes composite spacings. -/
theorem bam_cross (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (small : BCrSmall Q e o G) :
    ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∃ b, rc_count Q e o b ∧ ∀ c p q n m a d v u x y z g t,
        rc_count Q e o c → ¬ SameRow Q c o → Within Q e o b c →
        rc_count Q e o p → ¬ SameRow Q p o → rc_count Q e o q → ¬ SameRow Q q o →
        rc_count Q e o n → rc_count Q e o m →
        CountDivision Q e o p n c a → CountDivision Q e o q m c d →
        BKAt Q e o G n p v → BKAt Q e o G m q u →
        am_mul Q e o q v x → am_mul Q e o p u y → IntrinsicSum Q z y x →
        am_mul Q e o k z g → am_mul Q e o n m t → Box Q e o g t := by
  intro k hk nk
  have grp := an_group w
  obtain ⟨l,two⟩ := grp.reversible.toProbeSum.total e e
  obtain ⟨j,hj,lk⟩ := cd_mul w (rc_succ (count_one w) two) hk
  obtain ⟨b,hb,err⟩ := bor_error w data small hj (aq_live w lk (ri_two_live w two) nk)
  refine ⟨b,hb,?_⟩
  intro c p q n m a d v u x y z g t hc nc bc hp np hq nq hn hm left right atN atM qv pu zy kz nm
  obtain ⟨s,hs,cc⟩ := cd_mul w hc hc
  obtain ⟨P₀,hP,ps⟩ := cd_mul w hp hs
  obtain ⟨Q₀,hQ,qs⟩ := cd_mul w hq hs
  obtain ⟨r,hr,pr⟩ := cd_mul w hp hQ
  have qr := packet_commute w ps qs pr
  obtain ⟨T₀,total⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hc
  obtain ⟨V₀,pT,_⟩ := am_total w (cd_axis w hp) T₀
  obtain ⟨U₀,qT,_⟩ := am_total w (cd_axis w hq) T₀
  obtain ⟨W₀,pU,_⟩ := am_total w (cd_axis w hp) U₀
  have qV := packet_commute w pT qT pU
  obtain ⟨V₁,V₂,vV,jV,boxV⟩ := err c p a n v T₀ V₀ s P₀ hc nc bc hp np hn left atN total pT cc ps
  obtain ⟨U₁,U₂,uU,jU,boxU⟩ := err c q d m u T₀ U₀ s Q₀ hc nc bc hq nq hm right atM total qT cc qs
  obtain ⟨X₀,qV₁,_⟩ := am_total w (cd_axis w hq) V₁
  obtain ⟨Y₀,pU₁,_⟩ := am_total w (cd_axis w hp) U₁
  have xX := ag_distrib w vV qv qV₁ qV
  have yY := ag_distrib w uU pu pU₁ pU
  obtain ⟨Z₀,zX⟩ := grp.reversible.toProbeSum.total z X₀
  have ZY := grp.cancel (az_rotate w (an_swap w zy) zX xX) yY am_refl
  have zY := (ag_rows w am_refl am_refl ZY).mp zX
  have hx := whole_mul w (.inl hq) ((bk_at_data w data hn).2.1 p v hp np atN) qv
  have hy := whole_mul w (.inl hp) ((bk_at_data w data hm).2.1 q u hq nq atM) pu
  obtain ⟨J₀,jz,_⟩ := am_total w (cd_axis w hj) z
  obtain ⟨J₁,jX,_⟩ := am_total w (cd_axis w hj) X₀
  obtain ⟨J₂,jY,_⟩ := am_total w (cd_axis w hj) Y₀
  have bound : Box Q e o g r := by
    refine bb_middle_half w two hk lk (bpo_diff w hx hy zy) hr kz jz ?_
    intro _ rr
    exact bq_box_diff w (bq_box_mul w (be_self w hp) boxU (packet_commute w jU pU₁ jY) pr)
      (bq_box_mul w (be_self w hq) boxV (packet_commute w jV qV₁ jX) qr)
      (ag_distrib w zY jz jX jY) rr
  obtain ⟨_,ha,_,L,pc,La⟩ := left
  obtain ⟨_,hd,_,R,qc,Rd⟩ := right
  have LR := am_compose w pc (packet_commute w qc cc qs) pr
  exact be_extent w (bwn_budget_pair w (count_mul w hp hc pc) hm
    ⟨a,ha,La⟩ ⟨d,hd,Rd⟩ LR nm) bound

#print axioms bam_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

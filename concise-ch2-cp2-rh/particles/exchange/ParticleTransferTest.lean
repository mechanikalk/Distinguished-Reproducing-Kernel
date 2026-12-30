import ParticleResponseReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}

/-- Compare quadrance on the first component with spread on the
    next component, with one rate on each reading. -/
def TransferStep (Q : X → X → Prop) (e o q s a b U V : X) : Prop :=
  ∃ i j z, am_mul Q e o q a i ∧ am_mul Q e o s b j ∧
    am_mul Q e o U i z ∧ am_mul Q e o V j z

/-- Use the same three rates on every measured degree row.
    The reverse rates are the first three single-report counts. -/
def TransferTest (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    (r t U V W : X) : Prop :=
  ∀ x a q s m B C D, DegreeRow Q e o K x a q s m B C D →
    TransferStep Q e o q s m B U e ∧ TransferStep Q e o q s B C V r ∧
    TransferStep Q e o q s C D W t

/-- Multiply before comparing, so a vanishing reading is allowed.
    The three identities are 3qm = sB, 2qB = 2sC and qC = 3sD. -/
theorem particle_transfer_row (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    TransferTest Q e o K r t t r e := by
  intro x a q s m B C D row
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,⟨_,ss',sm⟩,_⟩ := particle_row_terms w kc lp two three row
  obtain ⟨u,v,i,j,_,ss,qq,qu,sv,ti,tj,qd,_⟩ := particle_row_normal w kc lp two three row
  have su := am_move w sm am_refl (am_congr w ss' ss am_refl am_refl) am_refl
  have rq := ad_axis w qq
  have rs := ad_axis w ss
  have rt := ad_axis w ti
  obtain ⟨l,qm,_⟩ := am_total w rq m
  obtain ⟨_,tl,_⟩ := am_total w rt l
  have sb := raq_cross w ti (raq_cross w qu su qm) tl
  obtain ⟨p,qp,_⟩ := am_total w rq s
  have si := raq_cross w qp ss qu
  have qj := raq_cross w (aq_comm w qp rs) qq sv
  obtain ⟨h,qi,_⟩ := am_total w rq i
  have sj := raq_cross w qj si qi
  obtain ⟨b,th,_⟩ := am_total w rt h
  have qb := raq_cross w ti qi th
  have sc := raq_cross w tj sj th
  obtain ⟨_,rb,_⟩ := am_total w (an_sum_axis w am_unit am_unit two) b
  obtain ⟨c,sd,_⟩ := am_total w rs D
  obtain ⟨_,tc,_⟩ := am_total w rt c
  have qc := raq_cross w tj (raq_cross w sv qd sd) tc
  exact ⟨⟨_,_,_,qm,sb,tl,am_one_left⟩,⟨_,_,_,qb,sc,rb,rb⟩,⟨_,_,_,qc,sd,am_one_left,tc⟩⟩

/-- The unit column at the unit input supplies a critical row on
    which all three forward readings detect their multipliers. -/
theorem particle_transfer_critical (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    ∃ a q s m B C D, DegreeRow Q e o K e a q s m B C D ∧ Critical Q e o s ∧
      ¬ SameRow Q q o ∧ ¬ SameRow Q m o ∧ ¬ SameRow Q B o ∧ ¬ SameRow Q C o := by
  obtain ⟨a,q,s,m,B,C,D,row,reverse,line,_⟩ := particle_calibration w kc lp two three e
  have crit := line.mpr (ap_unique w row.1 (ap_scalar w am_unit))
  obtain ⟨md,bc⟩ := reverse.mpr crit
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,nm,sm,_⟩ := particle_row_terms w kc lp two three row
  obtain ⟨_,_,_,_,_,ss,_,qu,_,ti,_,qd,_⟩ := particle_row_normal w kc lp two three row
  have nq : ¬ SameRow Q q o := fun qo => nm (am_trans md ((am_zero w qd).mpr (.inl qo)))
  have ns : ¬ SameRow Q s o := fun so => nm ((hs_cube_zero w sm).mpr so)
  have nt := roc_live w (rc_succ (count_one w) two) three
  have nb := aq_live w ti nt (aq_live w qu nq (aq_live w ss ns ns))
  exact ⟨a,q,s,m,B,C,D,row,crit,nq,nm,nb,fun co => nb (am_trans bc co)⟩

/-- The same live input and the same reverse reading determine
    the forward multiplier up to row agreement. -/
theorem particle_transfer_unique (w : rw_marked Q e o f M D₀ P)
    (nq : ¬ SameRow Q q o) (na : ¬ SameRow Q a o)
    (first : TransferStep Q e o q s a b U V) (second : TransferStep Q e o q s a b W V) :
    SameRow Q U W := by
  obtain ⟨_,_,_,qa,sb,ui,vj⟩ := first
  obtain ⟨_,_,_,qa',sb',wi,vj'⟩ := second
  have zz := am_congr w vj' vj am_refl (am_congr w sb' sb am_refl am_refl)
  exact particle_action_cancel w (aq_live w qa nq na) ui
    (am_move w wi am_refl (am_congr w qa' qa am_refl am_refl) zz)

/-- A single critical observation fixes all three rates. Their
    values satisfy the comparisons throughout the measured domain. -/
theorem particle_transfer_test (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    TransferTest Q e o K r t U V W ↔ SameRow Q U t ∧ SameRow Q V r ∧ SameRow Q W e := by
  have all := particle_transfer_row w kc lp two three
  constructor
  · intro test
    obtain ⟨a,q,s,m,B,C,D,row,_,nq,nm,nb,nc⟩ := particle_transfer_critical w kc lp two three
    obtain ⟨a₁,b₁,c₁⟩ := test e a q s m B C D row
    obtain ⟨a₂,b₂,c₂⟩ := all e a q s m B C D row
    exact ⟨particle_transfer_unique w nq nm a₁ a₂,particle_transfer_unique w nq nb b₁ b₂,
      particle_transfer_unique w nq nc c₁ c₂⟩
  rintro ⟨ut,vr,we⟩ x a q s m B C D row
  have move : ∀ {i j u v l}, SameRow Q u v → TransferStep Q e o q s i j v l →
      TransferStep Q e o q s i j u l := by
    rintro i j u v l uv ⟨_,_,_,qi,sj,vp,lz⟩
    exact ⟨_,_,_,qi,sj,am_move w vp (am_rev uv) am_refl am_refl,lz⟩
  obtain ⟨first,middle,last⟩ := all x a q s m B C D row
  exact ⟨move ut first,move vr middle,move we last⟩

#print axioms TransferStep
#print axioms TransferTest
#print axioms particle_transfer_row
#print axioms particle_transfer_critical
#print axioms particle_transfer_unique
#print axioms particle_transfer_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

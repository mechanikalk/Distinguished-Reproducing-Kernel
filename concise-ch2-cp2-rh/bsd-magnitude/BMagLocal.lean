import BLfReturn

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

/-- The discarded part of the one-step column identity is divisible
    by p, so the nonzero residue of the first reading persists. -/
theorem bmag_residue (w : rw_marked Q e o f M D P)
    (law : BULaw Q e o (BULocal Q e o A B h))
    (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h)
    (pa : BUCoeff Q e o A B h p a) (pow : rpow_at Q e o p k d)
    (na : ¬ BPEven Q e o p a) :
    ∃ u, BUCoeff Q e o A B h d u ∧ ¬ BPEven Q e o p u := by
  have data := bu_data w law
  have stride := bk_stride w data hp.1 hp.2.1
  have ha := data.2.1 p a hp.1 hp.2.1 pa
  refine (pow.2 (fun _ i => rc_count Q e o i ∧ ¬ SameRow Q i o ∧
    ∃ u, BUCoeff Q e o A B h i u ∧ ¬ BPEven Q e o p u) ?_ ?_).2.2
  · intro _ i _ ie
    exact ⟨count_move w (count_one w) (am_rev ie),
      fun io => am_one_live w (am_trans (am_rev ie) io),
      e,bu_start ie am_refl,bp_odd_one w hp⟩
  rintro _ _ i j ⟨hi,ni,y,iy,ny⟩ _ pi
  have hj := count_mul w hp.1 hi pi
  have nj := aq_live w pi hp.2.1 ni
  obtain ⟨x,jx⟩ := data.1 j hj nj
  obtain ⟨z,iz⟩ := stride.1 i hi ni
  obtain ⟨l,r,pz,ay,xl⟩ := be_column_multiple w law hp ph pa hi pi jx iy iz
  refine ⟨hj,nj,x,jx,?_⟩
  intro dx
  exact bp_odd_product w hp ha (data.2.1 i y hi ni iy) na ny ay
    (bp_even_add w dx ⟨z,stride.2.1 i z hi ni iz,pz⟩ xl)

/-- A blank first reading forces the sign to reverse each time
    the input is multiplied by p squared. -/
theorem bmag_alternate (w : rw_marked Q e o f M D P)
    (law : BULaw Q e o (BULocal Q e o A B h))
    (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h)
    (pa : BUCoeff Q e o A B h p a) (pow : rpow_at Q e o p k d)
    (ao : SameRow Q a o) :
    ∀ s, am_mul Q e o d d s → ∃ u, BUCoeff Q e o A B h s u ∧
      (SameRow Q u d ∨ IntrinsicSum Q d u o) := by
  have data := bu_data w law
  refine (pow.2 (fun _ i => rc_count Q e o i ∧ ¬ SameRow Q i o ∧
    ∀ s, am_mul Q e o i i s → ∃ u, BUCoeff Q e o A B h s u ∧
      (SameRow Q u i ∨ IntrinsicSum Q i u o)) ?_ ?_).2.2
  · intro _ i _ ie
    refine ⟨count_move w (count_one w) (am_rev ie),
      fun io => am_one_live w (am_trans (am_rev ie) io),?_⟩
    intro s ii
    exact ⟨i,bu_start (am_congr w ii am_one_left ie ie) ie,.inl am_refl⟩
  rintro _ _ i j ⟨hi,ni,prev⟩ _ pi
  refine ⟨count_mul w hp.1 hi pi,aq_live w pi hp.2.1 ni,?_⟩
  intro t jj
  obtain ⟨s,hs,ii⟩ := cd_mul w hi hi
  have ns := aq_live w ii ni ni
  obtain ⟨m,hm,ps⟩ := cd_mul w hp.1 hs
  have nm := aq_live w ps hp.2.1 ns
  have pm := bhc_assoc w pi (packet_commute w pi ii ps) jj
  obtain ⟨u,su,sign⟩ := prev s ii
  obtain ⟨v,mv⟩ := data.1 m hm nm
  obtain ⟨x,tx⟩ := data.1 t (count_mul w hp.1 hm pm) (aq_live w pm hp.2.1 nm)
  obtain ⟨l,r,pu,av,xl⟩ := be_column_pair w law hp ph pa hs ps pm su mv tx
  have lx := an_swap w ((ag_rows w am_refl am_refl ((am_zero w av).mpr (.inl ao))).mp xl)
  refine ⟨x,tx,?_⟩
  rcases sign with ui|iu
  · exact .inr ((ag_rows w (am_congr w pu pi am_refl ui) am_refl am_refl).mp lx)
  exact .inl (an_unique w lx (an_swap w (ag_distrib w iu pi pu
    (am_zero_right w (cd_axis w hp.1)))))

/-- Both alternatives use the original prime value, mask and coefficient.
    In the second case the absolute value at d squared is precisely d. -/
theorem bmag_local (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (hp : CountPrime Q e o p)
    (ph : ¬ CountDvd Q e o p h) (pa : BUCoeff Q e o A B h p a)
    (pow : rpow_at Q e o p k d) :
    (¬ BPEven Q e o p a → ∃ u, BUCoeff Q e o A B h d u ∧ ¬ SameRow Q u o) ∧
    (SameRow Q a o → ∀ s, am_mul Q e o d d s →
      ∃ u, BUCoeff Q e o A B h s u ∧ (SameRow Q u d ∨ IntrinsicSum Q d u o)) := by
  have law := bu_law w hA hB ((bu_mask w hA hB).2 h mask).1
  refine ⟨?_,bmag_alternate w law hp ph pa pow⟩
  intro na
  obtain ⟨u,du,nu⟩ := bmag_residue w law hp ph pa pow na
  exact ⟨u,du,fun uo => nu ⟨o,.inl (rc_null am_refl),
    am_move w (am_zero_right w (cd_axis w hp.1)) am_refl am_refl (am_rev uo)⟩⟩

#print axioms bmag_residue
#print axioms bmag_alternate
#print axioms bmag_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

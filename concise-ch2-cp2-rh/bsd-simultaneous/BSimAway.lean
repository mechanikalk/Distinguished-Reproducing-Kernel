import BAmReturn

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

/-- Both signs of every earlier mark miss each sufficiently late
    c outside a finite set of primes that can still depend on c. -/
theorem bsim_away (w : rw_marked Q e o f M D P)
    (list : BVList Q e o A B i F) :
    ∃ b, rc_count Q e o b ∧ ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
      Within Q e o b c → BVOutside Q e o (fun p =>
      ∀ a y, F a y → ¬ BVAt Q e o p y c ∧
        ∀ z, IntrinsicSum Q y z o → ¬ BVAt Q e o p z c) := by
  refine list (fun _ F => ∃ b, rc_count Q e o b ∧ ∀ c, rc_count Q e o c →
    ¬ SameRow Q c o → Within Q e o b c → BVOutside Q e o (fun p =>
      ∀ a y, F a y → ¬ BVAt Q e o p y c ∧
        ∀ z, IntrinsicSum Q y z o → ¬ BVAt Q e o p z c)) ?_ ?_
  · intro _ _
    exact ⟨o,rc_null am_refl,fun _ _ _ _ => bv_all w (fun _ _ _ _ no => no.elim)⟩
  rintro _ _ H x y ⟨b,hb,old⟩ _ pt _
  obtain ⟨z,neg,_⟩ := (an_group w).inverse y
  obtain ⟨l,hl,py⟩ := bor_past w pt.2.1
  have rz := (bcu_reverse w pt neg).2.1
  obtain ⟨k,hk,pz⟩ := bor_past w rz
  obtain ⟨r,hr,both⟩ := bb_middle_after w hl hk
  obtain ⟨g,hg,all⟩ := bb_middle_after w hb hr
  refine ⟨g,hg,?_⟩
  intro c hc nc gc
  obtain ⟨bc,rc,_⟩ := all c gc
  obtain ⟨lc,kc,_⟩ := both c rc
  have rc' := zr_whole w (.inl hc)
  have left := bv_separate w rc' pt.2.1 (py c hc nc lc)
  have right := bv_separate w rc' rz (pz c hc nc kc)
  refine bv_map (bv_join w (old c hc nc bc) (bv_join w left right)) ?_
  rintro p hp ⟨prior,ny,nz⟩ a v (hit|⟨_,vy⟩)
  · exact prior a v hit
  refine ⟨fun seen => ny c (bv_equal w hp am_refl) (bv_at_move w seen vy am_refl),?_⟩
  intro u vu seen
  have uz := (an_group w).cancel ((ag_rows w vy am_refl am_refl).mp vu) neg am_refl
  exact nz c (bv_equal w hp am_refl) (bv_at_move w seen uz am_refl)

/-- One finite exception works simultaneously through each chosen
    endpoint. The lower cutoff b stays fixed as that endpoint moves. -/
theorem bsim_window (w : rw_marked Q e o f M D P)
    (list : BVList Q e o A B i F) :
    ∃ b, rc_count Q e o b ∧ ∀ l, rc_count Q e o l →
      BVOutside Q e o (fun p => ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
      Within Q e o b c → Within Q e o c l → ∀ a y, F a y → ¬ BVAt Q e o p y c ∧
        ∀ z, IntrinsicSum Q y z o → ¬ BVAt Q e o p z c) := by
  obtain ⟨b,hb,away⟩ := bsim_away w list
  refine ⟨b,hb,?_⟩
  intro l hl
  refine rc_induct hl (fun l => BVOutside Q e o (fun p => ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
      Within Q e o b c → Within Q e o c l → ∀ a y, F a y → ¬ BVAt Q e o p y c ∧
        ∀ z, IntrinsicSum Q y z o → ¬ BVAt Q e o p z c)) ?_ ?_
  · intro _ lo
    refine bv_all w ?_
    rintro _ _ c hc nc _ ⟨d,hd,cd⟩
    exact (nc (ro_proper w (roc_nonnegative w hc) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl lo).mp cd)).1).elim
  intro i j hi prev ij
  have hj := rc_succ hi ij
  have now : BVOutside Q e o (fun p => Within Q e o b j →
      ∀ a y, F a y → ¬ BVAt Q e o p y j ∧
        ∀ z, IntrinsicSum Q y z o → ¬ BVAt Q e o p z j) := by
    rcases bds_bound w (.inl hb) hj with jb|bj
    · exact bv_all w (fun _ _ bj => (read_no_back w jb bj).elim)
    exact bv_map (away j hj (roc_live w hi ij) bj) (fun _ _ hit _ => hit)
  refine bv_map (bv_join w prev now) ?_
  rintro p _ ⟨earlier,last⟩ c hc nc bc cj
  rcases hs_row_cases w c j with eq|ne
  · intro a y ay
    obtain ⟨left,right⟩ := last (within_trans w bc cj) a y ay
    exact ⟨fun hit => left (bv_at_move w hit am_refl eq),
      fun z yz hit => right z yz (bv_at_move w hit am_refl eq)⟩
  exact earlier c hc nc bc (bqh_back w ij cj ne)

#print axioms bsim_away
#print axioms bsim_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

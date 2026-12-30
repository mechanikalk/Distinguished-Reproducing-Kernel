import BOrFactor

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

/-- A fixed rational ordinate differs from every sufficiently
    large positive count. Work with its actual clearing. -/
theorem bor_past (w : rw_marked Q e o f M D P) (hy : ZRational Q e o y) :
    ∃ b, rc_count Q e o b ∧ ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
      Within Q e o b c → ¬ SameRow Q c y := by
  obtain ⟨d,u,hd,nd,hu,dy⟩ := hy
  obtain ⟨v,uv,_⟩ := (an_group w).inverse u
  obtain ⟨b,hb,_,late⟩ := bor_rise w (whole_neg w hu uv)
  refine ⟨b,hb,?_⟩
  intro c hc nc bc cy
  have cd := aq_comm w (am_move w dy am_refl (am_rev cy) am_refl) (cd_axis w hc)
  have cu := divisor_within w hc (aq_live w cd nc nd) ⟨d,hd,cd⟩
  obtain ⟨j,_,nj,uj⟩ := late u (within_trans w bc cu)
  exact nj ((an_group w).single uj uv)

/-- Fix the entire earlier list before choosing c. For each late c,
    outside one finite exception, every cell on that row is unmarked.
    Its abscissa may vary with the prime. -/
theorem bor_avoid (w : rw_marked Q e o f M D P) (list : BVList Q e o A B i F) :
    ∃ b, rc_count Q e o b ∧ ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
      Within Q e o b c → BVOutside Q e o (fun p =>
        ∀ t a, BQCell Q e o p t a c → ¬ BVMarked Q e o p F t) := by
  refine list (fun _ H => ∃ b, rc_count Q e o b ∧ ∀ c, rc_count Q e o c →
    ¬ SameRow Q c o → Within Q e o b c → BVOutside Q e o (fun p =>
      ∀ t a, BQCell Q e o p t a c → ¬ BVMarked Q e o p H t)) ?_ ?_
  · intro _ _
    exact ⟨o,rc_null am_refl,fun _ _ _ _ =>
      bv_all w (fun _ _ _ _ _ ⟨_,_,no,_⟩ => no)⟩
  rintro _ _ H x y ⟨l,hl,old⟩ _ hit _
  obtain ⟨d,hd,new⟩ := bor_past w hit.2.1
  obtain ⟨b,hb,both⟩ := bb_middle_after w hl hd
  refine ⟨b,hb,?_⟩
  intro c hc nc bc
  obtain ⟨lc,dc,_⟩ := both c bc
  have apart := bv_separate w (zr_whole w (.inl hc)) hit.2.1 (new c hc nc dc)
  refine bv_map (bv_join w (old c hc nc lc) apart) ?_
  rintro p hp ⟨miss,sep⟩ t a cell ⟨u,v,mark,atT⟩
  rcases mark with prev|⟨_,vy⟩
  · exact miss t a cell ⟨u,v,prev,atT⟩
  obtain ⟨_,r,other,_,_,_,vr⟩ := atT
  have cr := (bq_cell_unique w hp.1 cell other am_refl).2
  exact sep c (bv_equal w hp am_refl) (bv_at_move w vr vy (am_rev cr))

#print axioms bor_past
#print axioms bor_avoid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

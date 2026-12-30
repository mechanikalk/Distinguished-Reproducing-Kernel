import BSxReturn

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

/-- The same cap controls every preceding double sum. At spacing
    one the stride is the original row at every positive input. -/
theorem bic_start (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (small : BCrSmall Q e o G) :
    ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∃ b, rc_count Q e o b ∧ ∀ m n u, rc_count Q e o m → Within Q e o b m →
        rc_count Q e o n → Within Q e o n m → BOTotal Q e o G n u → BEBox Q e o k m n u := by
  intro k hk nk
  obtain ⟨b,hb,all⟩ := bsx_cap w data small hk nk
  have one := count_one w
  have live := am_one_live w
  have stride := bk_stride w data one live
  refine ⟨b,hb,?_⟩
  intro m n u hm bm hn nm total
  obtain ⟨v,atN⟩ := (bk_at_data w data hn).1 e one live
  have same : SameRow Q u v := by
    refine bk_total_prefix w stride ?_ total atN
    intro i a d hi ni _ ia id
    exact stride.2.2 i i a d hi ni am_refl (.inl ⟨i,hi,am_one_left,ia⟩) id
  have unit : BKAt Q e o G n e u := ba_fold_move w atN (am_rev same)
  obtain ⟨c,tri⟩ := (bk_at_data w (ba_ones w) hn).1 e one live
  obtain ⟨d,hd,nn⟩ := cd_mul w hn hn
  obtain ⟨hc,_,ec,le⟩ := ba_triangle w one live hn nn tri
  obtain ⟨x,ku,_⟩ := am_total w (cd_axis w hk) u
  obtain ⟨y,_,md⟩ := cd_mul w hm hd
  obtain ⟨z,_,mc⟩ := cd_mul w hm hc
  exact ⟨x,d,y,ku,nn,md,be_extent w
    (be_mono w hm (be_order w one live hc hd ec am_one_left le) mc md)
    (all e m m n u c x z one live hm bm am_one_left hn nm unit tri ku mc)⟩

/-- At unit precision enlarge the cap once to cover any prescribed
    finite prefix. The radius is independent of the representatives. -/
theorem bic_radius (w : rw_marked Q e o f M D P)
    (start : ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∃ b, rc_count Q e o b ∧ ∀ m n u, rc_count Q e o m → Within Q e o b m →
        rc_count Q e o n → Within Q e o n m → BOTotal Q e o G n u → BEBox Q e o k m n u) :
    ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
      ∃ r, rc_count Q e o r ∧ ¬ SameRow Q r o ∧ ∀ n u,
        rc_count Q e o n → Within Q e o n m → BOTotal Q e o G n u → BEBox Q e o e r n u := by
  intro m hm nm
  obtain ⟨b,hb,all⟩ := start e (count_one w) (am_one_live w)
  obtain ⟨r,br⟩ := (an_group w).reversible.toProbeSum.total b m
  have hr := count_add w hb hm br
  have nr : ¬ SameRow Q r o := fun ro => nm
    (ro_proper w (roc_nonnegative w hb) (roc_nonnegative w hm)
      ((ag_rows w am_refl am_refl ro).mp br)).2
  exact ⟨r,hr,nr,fun n u hn bound =>
    all r n u hr ⟨m,hm,br⟩ hn (within_trans w bound ⟨b,hb,an_swap w br⟩)⟩

#print axioms bic_start
#print axioms bic_radius
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

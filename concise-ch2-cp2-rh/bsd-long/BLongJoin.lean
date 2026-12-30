import BMagReturn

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

/-- Extract the entry at the same endpoint even when the two
    scans picked different representatives for the preceding index. -/
theorem blong_peel (w : rw_marked Q e o f M D P)
    (hi : rc_count Q e o i) (id' : IntrinsicSum Q i e d) (dh : SameRow Q d h)
    (scan : BOScan Q e o F o h v) :
    ∃ j x y, SameRow Q i j ∧ BOScan Q e o F o j x ∧ F h y ∧ IntrinsicSum Q x y v := by
  obtain ⟨j,x,hj,prev,jh,add⟩ := (bo_cases scan).resolve_left
    (fun zero => roc_live w hi id' (am_trans dh zero.1))
  obtain ⟨_,y,hy,xy⟩ := add.resolve_right
    (fun miss => miss.1 (cd_zero w (rc_succ hj jh) am_refl))
  exact ⟨j,x,y,rc_injective w id' jh dh,prev,hy,xy⟩

/-- A zero-length scan has no error. -/
theorem blong_null (w : rw_marked Q e o f M D P)
    (xo : SameRow Q x o) (yo : SameRow Q y o) (zo : SameRow Q z o) (ho : SameRow Q h o)
    (cx : am_mul Q e o c x a) (py' : am_mul Q e o p y b) (tz : am_mul Q e o t z v)
    (gh : am_mul Q e o g h u) (ab : IntrinsicSum Q a b j) : BCnGap Q e o j v u := by
  have jo := am_trans (am_rev ((rc_add_zero w ((am_zero w py').mpr (.inr yo))).mp ab))
    ((am_zero w cx).mpr (.inr xo))
  have vo := (am_zero w tz).mpr (.inr zo)
  have uo := (am_zero w gh).mpr (.inr ho)
  exact ⟨o,(rc_add_zero w am_refl).mpr (am_trans vo (am_rev jo)),
    o,rc_null am_refl,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev uo)⟩,.inl am_refl⟩

/-- Sum the signed comparison through the same cutoff in all
    four scans. Each rounding cost is added once. -/
theorem blong_join (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (hp : rc_count Q e o p)
    (ht : rc_count Q e o t) (hg : rc_count Q e o g)
    (step : ∀ d d₁ d₂ d₃ x y z h a b v u j, rc_count Q e o d → ¬ SameRow Q d o →
      SameRow Q d d₁ → SameRow Q d d₂ → SameRow Q d d₃ →
      F d x → G d₁ y → H d₂ z → I d₃ h →
      am_mul Q e o c x a → am_mul Q e o p y b → am_mul Q e o t z v →
      am_mul Q e o g h u → IntrinsicSum Q a b j → BCnGap Q e o j v u)
    (left : BOScan Q e o F o r x) (extra : BOScan Q e o G o r y)
    (right : BOScan Q e o H o r z) (cost : BOScan Q e o I o r h)
    (cx : am_mul Q e o c x a) (py' : am_mul Q e o p y b) (tz : am_mul Q e o t z v)
    (gh : am_mul Q e o g h u) (ab : IntrinsicSum Q a b j) : BCnGap Q e o j v u := by
  have plus := (an_group w).reversible.toProbeSum.total
  refine left (fun d x => ∀ d₁ d₂ d₃ y z h a b v u j,
    SameRow Q d d₁ → SameRow Q d d₂ → SameRow Q d d₃ →
    BOScan Q e o G o d₁ y → BOScan Q e o H o d₂ z → BOScan Q e o I o d₃ h →
    am_mul Q e o c x a → am_mul Q e o p y b → am_mul Q e o t z v →
    am_mul Q e o g h u → IntrinsicSum Q a b j → BCnGap Q e o j v u)
    ?_ ?_ r r r y z h a b v u j am_refl am_refl am_refl extra right cost cx py' tz gh ab
  · intro d x do' xo d₁ d₂ d₃ y z h a b v u j dd₁ dd₂ dd₃ ly lz lh
    exact blong_null w xo (bk_empty w (am_trans (am_rev dd₁) do') ly)
      (bk_empty w (am_trans (am_rev dd₂) do') lz) (bk_empty w (am_trans (am_rev dd₃) do') lh)
  intro i d x₁ x hi ih id' add d₁ d₂ d₃ y z h a b v u j dd₁ dd₂ dd₃ ly lz lh cx py' tz gh ab
  have hd := rc_succ hi id'
  obtain ⟨_,x₂,dx,xx⟩ := add.resolve_right (fun miss => miss.1 (cd_zero w hd am_refl))
  obtain ⟨i₁,y₁,y₂,ii₁,oldY,dy,yy⟩ := blong_peel w hi id' dd₁ ly
  obtain ⟨i₂,z₁,z₂,ii₂,oldZ,dz,zz⟩ := blong_peel w hi id' dd₂ lz
  obtain ⟨i₃,h₁,h₂,ii₃,oldH,dh,hh⟩ := blong_peel w hi id' dd₃ lh
  obtain ⟨a₁,ca,_⟩ := am_total w (cd_axis w hc) x₁
  obtain ⟨b₁,pb,_⟩ := am_total w (cd_axis w hp) y₁
  obtain ⟨v₁,tv,_⟩ := am_total w (cd_axis w ht) z₁
  obtain ⟨u₁,gu,_⟩ := am_total w (cd_axis w hg) h₁
  obtain ⟨j₁,sum₁⟩ := plus a₁ b₁
  have first := ih i₁ i₂ i₃ y₁ z₁ h₁ a₁ b₁ v₁ u₁ j₁ ii₁ ii₂ ii₃ oldY oldZ oldH ca pb tv gu sum₁
  obtain ⟨a₂,cx₂,_⟩ := am_total w (cd_axis w hc) x₂
  obtain ⟨b₂,py₂,_⟩ := am_total w (cd_axis w hp) y₂
  obtain ⟨v₂,tz₂,_⟩ := am_total w (cd_axis w ht) z₂
  obtain ⟨u₂,gh₂,_⟩ := am_total w (cd_axis w hg) h₂
  obtain ⟨j₂,sum₂⟩ := plus a₂ b₂
  have last := step d d₁ d₂ d₃ x₂ y₂ z₂ h₂ a₂ b₂ v₂ u₂ j₂ hd (roc_live w hi id')
    dd₁ dd₂ dd₃ dx dy dz dh cx₂ py₂ tz₂ gh₂ sum₂
  exact bcn_gap_add w first last
    (bp_grid w (ag_distrib w xx ca cx₂ cx) (ag_distrib w yy pb py₂ py') ab sum₁ sum₂)
    (ag_distrib w zz tv tz₂ tz) (ag_distrib w hh gu gh₂ gh)

#print axioms blong_peel
#print axioms blong_null
#print axioms blong_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

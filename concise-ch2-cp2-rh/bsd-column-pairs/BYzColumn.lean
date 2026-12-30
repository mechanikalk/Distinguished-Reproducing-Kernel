import BYzColumnRoot
import BYzMixTally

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

theorem byz_col (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hA : Whole Q e o A) (hB : Whole Q e o B) :
    BYzData Q e o (BYzCol Q e o A p B) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,xa⟩ := byz_cubic w hA hx
    obtain ⟨v,root⟩ := byz_root_exists w hp (byz_whole w hA hx xa) hB
    exact ⟨v,a,xa,root⟩
  · rintro _ _ _ ⟨_,_,_,_,_,scan⟩
    exact .inl (count_read_counts w scan).2.1
  rintro x y _ _ _ xy ⟨_,xa,root⟩ ⟨_,yb,other⟩
  exact byz_root_same w hp (byz_cubic_same w xy xa yb) am_refl root other

theorem byz_vary (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hA : Whole Q e o A) (hx : rc_count Q e o x) :
    BYzData Q e o (fun B v => BYzCol Q e o A p B x v) := by
  refine ⟨fun _ hB => (byz_col w hp hA (.inl hB)).1 x hx,?_,?_⟩
  · exact fun _ _ hB col => (byz_col w hp hA (.inl hB)).2.1 x _ hx col
  rintro B D' _ _ _ bd ⟨_,xa,root⟩ ⟨_,xb,other⟩
  exact byz_root_same w hp (byz_cubic_same w am_refl xa xb) bd root other

/-- The label of a visited cell is its actual abscissa. -/
theorem byz_column_labels (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (sq : am_mul Q e o p p m) :
    BCvLabel Q e o p m C (fun i x => ∃ y, BQCell Q e o p i x y) := by
  rintro i ⟨hi,ni,im,_⟩
  obtain ⟨x,y,hx,_,xp,_,cell,_⟩ := (bq_grid w hp.1 hp.2.1 sq).1 i hi ni im
  refine ⟨⟨x,hx,xp,y,cell⟩,?_,?_⟩
  · rintro _ _ ⟨_,left⟩ ⟨_,right⟩
    exact (bq_cell_unique w hp.1 left right am_refl).1
  rintro _ _ ⟨z,l,li,div⟩ uv
  exact ⟨z,l,li,residue_move w div uv⟩

/-- The hits with fixed first coordinate are precisely the ordinates
    whose squares agree with the translated cubic reading. -/
theorem byz_column_table (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hA : Whole Q e o A) (hB : Whole Q e o B)
    (sq : am_mul Q e o p p m) (hx : rc_count Q e o x) (xa : BYzCubic Q e o A x a)
    (test : ∀ i, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i m →
      (C i ↔ BUHit Q e o A B p i ∧ ∃ y, BQCell Q e o p i x y)) :
    BCvTable Q e o p m C (fun z y => SameRow Q z x ∧ rc_count Q e o z ∧
      ∃ t, IntrinsicSum Q a B t ∧ BCvRoot Q e o p y t) := by
  intro i z y hi ni im cell
  have hy := (bcv_limits w hp sq hi ni im cell).2.1
  have onX : SameRow Q z x → BQCell Q e o p i x y := by
    obtain ⟨l,li,div⟩ := cell
    exact fun zx => ⟨l,li,residue_move w div zx⟩
  obtain ⟨r,s,cube,ax,rs⟩ := xa
  have probe : ∀ t, IntrinsicSum Q a B t →
      (BUProbe Q e o A B p x y ↔ BCvRoot Q e o p y t) :=
    fun t ab => bcv_probe w hp hA hB hx hy
      ⟨r,s,a,t,cube,ax,rs,ab,bv_equal w hp am_refl⟩
  constructor
  · intro ci
    obtain ⟨hit,_,other⟩ := (test i hi ni im).mp ci
    have zx := (bq_cell_unique w hp.1 cell other am_refl).1
    obtain ⟨t,ab⟩ := (an_group w).reversible.toProbeSum.total a B
    exact ⟨zx,count_move w hx (am_rev zx),t,ab,(probe t ab).mp ((bu_cell w hA hB hp (onX zx)).mp hit)⟩
  rintro ⟨zx,_,t,ab,yt⟩
  exact (test i hi ni im).mpr
    ⟨(bu_cell w hA hB hp (onX zx)).mpr ((probe t ab).mpr yt),y,onX zx⟩

/-- Partition the original grid by abscissa and append the single
    extra unit only after summing all the column counts. -/
theorem byz_columns (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hA : Whole Q e o A) (hB : Whole Q e o B)
    (grid : BUCount Q e o A B p N) :
    ∃ c, BYzSum Q e o p (BYzCol Q e o A p B) c ∧ IntrinsicSum Q c e N := by
  obtain ⟨m,c,_,sq,scan,ce⟩ := grid
  refine ⟨c,byz_tally w hp.1 (byz_column_labels w hp sq) ?_ scan,ce⟩
  intro x hx xp V test u j read
  obtain ⟨_,a,xa,W,l,row,roots⟩ := (byz_col w hp hA hB).1 x hx
  have table := byz_column_table w hp hA hB sq hx xa test
  have eq := bcv_rect_column (C:=rc_count Q e o) w hp sq hx xp hx row table roots read
  exact ⟨a,xa,W,l,row,bce_read_move w roots (am_rev eq)⟩

#print axioms byz_col
#print axioms byz_vary
#print axioms byz_column_labels
#print axioms byz_column_table
#print axioms byz_columns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

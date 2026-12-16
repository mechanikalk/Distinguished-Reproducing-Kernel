import RangeGenerated
import RangeQuarter


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release Temperature

open NativeIncidencePlane (Power Numeral)
variable {i j : Nat} {h k l : X}

variable {S T : X → Prop} {q g i' j' : X} {n : Nat}

/-- Pointwise uniqueness among nonempty fixed sets. The full set is
    always one such set under the comparison law. -/
def Unique (K : X → X → X → Prop) : Prop :=
  ∀ S T : X → Prop, Fixed K S → Fixed K T → ∀ x, S x ↔ T x

theorem unique_iff (law : ReturnsAt K e f o) :
    Unique K ↔ ∀ x, Generated K x := by
  constructor
  · exact fun eq x => (eq _ _ (generated_fixed law) (full law) x).mpr trivial
  exact fun all S T hs ht x => ⟨fun _ => (generated_iff law).mp (all x) T ht,
    fun _ => (generated_iff law).mp (all x) S hs⟩

/-- Fixed-set uniqueness has exactly the cost of bounding every
    nonnegative scalar by a natural mark. -/
theorem unique_bound (law : ReturnsAt K e f o) :
    Unique K ↔ ∀ z, SquareValue (Links K) e f z →
      ∃ m, Mark (Links K) e m ∧ NormBelow (Links K) e f z m := by
  apply Iff.trans (unique_iff law)
  constructor
  · intro all z sz
    obtain ⟨p,anc,_⟩ := geometry law
    obtain ⟨_,_,row,_⟩ := Release.rises law z
    obtain ⟨m,mm,le⟩ := (reach_iff law row).mp (all z)
    exact ⟨m,mm,norm_trans p anc ((norm_test p anc _ _).mp (beyond law sz row).1) le⟩
  exact fun bound x => reaches law bound x

theorem interior_below (law : ReturnsAt K e f o) (h : Interior K e f m x) :
    Precedes K x m := by
  have v := closed_of_interior law h
  have sm := (visible_scale law v).1
  obtain ⟨a,_,kx,_⟩ := Release.rises law x
  exact chain law (inflation law kx).1 ((cone_iff law (diagonal law kx).1 sm).mpr
    ((History.visible_iff law kx).mp v))

/-- The union of the growing radii consists exactly of the points that
    can be resolved by a generated label at a strictly admissible reading. -/
theorem accessible (law : ReturnsAt K e f o) :
    Generated K x ↔ ∃ n m, Growth.Stage K n m ∧ Interior K e f m x := by
  constructor
  · rintro ⟨n,m,sm,xm⟩
    obtain ⟨a,b,ma,kb,_⟩ := Release.rises law m
    have sa : Growth.Stage K (n+1) a := .inr ⟨m,m,sm,sm,ma⟩
    exact ⟨n+2,b,.inr ⟨a,a,sa,sa,kb⟩,enough law ma kb x xm⟩
  rintro ⟨n,m,sm,test⟩
  exact ⟨n,m,sm,interior_below law test⟩

theorem joint_stage (law : ReturnsAt K e f o) (fs : Batch S) (get : ∀ x, S x → Generated K x) :
    ∃ n m, Growth.Stage K n m ∧ ∀ x, S x → Precedes K x m := by
  obtain ⟨U,finite,eq⟩ := fs
  have aux : (∀ x, U x → Generated K x) → ∃ n, ∀ x, U x → Hull K (Growth.Stage K n) x := by
    apply finite (fun A => (∀ x, A x → Generated K x) → ∃ n, ∀ x, A x → Hull K (Growth.Stage K n) x)
    · exact fun _ => ⟨0,fun _ h => h.elim⟩
    intro A a ih all
    obtain ⟨i,old⟩ := ih (fun x h => all x (.inl h))
    obtain ⟨j,v,sv,av⟩ := all a (.inr rfl)
    refine ⟨i+j,?_⟩
    rintro x (hx|rfl)
    · obtain ⟨y,sy,xy⟩ := old x hx
      exact ⟨y,Growth.later (Nat.le_add_right i j) sy,xy⟩
    exact ⟨v,Growth.later (Nat.le_add_left j i) sv,av⟩
  obtain ⟨n,visit⟩ := aux (fun x h => get x ((eq x).mpr h))
  obtain ⟨m,sm,top⟩ := maximal law n
  exact ⟨n,m,sm,fun x sx => (principal law sm top x).mp (visit x ((eq x).mp sx))⟩

/-- One temperature and one generated comparison suffice for a whole
    finite batch, precisely when the nonempty radial fixed set is unique. -/
theorem unique_batch (law : ReturnsAt K e f o) :
    Unique K ↔ ∀ S, Batch S → ∃ n m, Growth.Stage K n m ∧
      ∀ x, S x → ∃ w u, Weight K e f x 2 w ∧ Times (Links K) e f m w u ∧
        NormBelow (Links K) e f e u := by
  apply Iff.trans (unique_iff law)
  constructor
  · intro all S fs
    obtain ⟨n,x,sx,top⟩ := joint_stage law fs (fun y _ => all y)
    obtain ⟨a,b,kx,kb,_⟩ := Release.rises law x
    have sa : Growth.Stage K (n+1) a := .inr ⟨x,x,sx,sx,kx⟩
    obtain ⟨p,_,_,_⟩ := geometry law
    have sq := (diagonal law kx).1
    have ra := (norm_square_fixed p sq).1
    obtain ⟨_,aa⟩ := p.product ra ra
    exact ⟨n+2,b,.inr ⟨a,a,sa,sa,kb⟩,
      fun y sy => (quarter law kx aa).mpr (grows_square law sq aa kb) y (top y sy)⟩
  intro test x
  obtain ⟨n,m,sm,all⟩ := test _ (Release.single x)
  obtain ⟨w,u,wt,mw,eu⟩ := all x rfl
  exact (accessible law).mpr ⟨n,m,sm,2,1,w,u,Nat.le_refl 1,(sharp law).mpr (Nat.le_refl 2),
    (represented law).mpr wt,mw,eu⟩

/-- At any fixed scale, even closed visibility excludes every covering state
    containing that scale, independently of the cardinality of the state. -/
theorem no_internal (law : ReturnsAt K e f o) (sm : S m) :
    ¬ ∀ x, S x → History.Visible K e f m x := by
  intro all
  exact escape law sm ((response_iff law (visible_scale law (all m sm)).1).mp all)

#print axioms Unique
#print axioms unique_iff
#print axioms unique_bound
#print axioms interior_below
#print axioms accessible
#print axioms joint_stage
#print axioms unique_batch
#print axioms no_internal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range

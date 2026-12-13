import AllRelations

/-!
Two rows and three columns of *sites*. The square comparison table has
six rows and six columns. Its two primitive facts are agreement of row
and agreement of column, determined separately before giving K.

The rational kernel is the projection onto the graph of 2J/3 - I, with J
the 3×3 all-ones matrix. The old integer matrix fails the same square test.
-/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram.SymmetryTest.Six
open LocalBook (Pressure)
inductive Col where
  | a | b | c
  deriving DecidableEq
open Col
abbrev Pt := Bool × Col
def side (x y : Pt) := decide (x.1 = y.1)
def column (x y : Pt) := decide (x.2 = y.2)
def law (u : Pt → Pt) := ∀ x y,
  side (u x) (u y) = side x y ∧ column (u x) (u y) = column x y

def code : Bool → Bool → Rat
  | true, true => 1/2
  | true, false => 0
  | false, true => -1/6
  | false, false => 1/3

def K (x y : Pt) := code (side x y) (column x y)
abbrev Q (x y : Pt) := x.1 = y.1 ∧ x.2 ≠ y.2
def turn (x : Pt) : Pt := (!x.1,x.2)

theorem reads : ∀ x y, Q x y ↔ K x y = 0 := by
  rintro ⟨s,i⟩ ⟨t,j⟩
  cases s <;> cases t <;> cases i <;> cases j <;> decide +kernel

theorem symmetric : ∀ x y, K x y = K y x := by
  rintro ⟨s,i⟩ ⟨t,j⟩
  cases s <;> cases t <;> cases i <;> cases j <;> decide +kernel

theorem decode {x y z w : Pt} (eq : K x y = K z w) :
    side x y = side z w ∧ column x y = column z w := by
  have h : ∀ r s t u, code r s = code t u → r=t ∧ s=u := by
    intro r s t u
    cases r <;> cases s <;> cases t <;> cases u <;> decide +kernel
  exact h _ _ _ _ eq

theorem exact_law (u : Pt → Pt) : law u ↔ Preserves K u := by
  refine ⟨fun h x y => ?_,fun h x y => decode (h x y)⟩
  unfold K
  rw [(h x y).1, (h x y).2]

/-- The motion can be read from one row. Its result is unique. -/
theorem generated : ∀ x y, K x y < 0 ↔ y = turn x := by
  rintro ⟨s,i⟩ ⟨t,j⟩
  cases s <;> cases t <;> cases i <;> cases j <;> decide +kernel

theorem turn_twice (x : Pt) : turn (turn x) = x := by
  cases x with | mk s i => cases s <;> rfl

theorem free (x : Pt) : turn x ≠ x := by
  cases x with | mk s i => cases s <;> intro h <;> cases h

theorem turn_law : law turn := by
  rintro ⟨s,i⟩ ⟨t,j⟩
  cases s <;> cases t <;> exact ⟨rfl,rfl⟩

theorem natural (u : Pt → Pt) (h : law u) (x : Pt) : turn (u x) = u (turn x) := by
  apply Eq.symm
  apply (generated _ _).mp
  rw [(exact_law u).mp h]
  exact (generated _ _).mpr rfl

theorem datum : FullDatum law K Q turn :=
  ⟨⟨(false,a),(false,a),by decide +kernel⟩,reads,fun u _ => exact_law u,turn_twice,
    ⟨_,free (false,a)⟩,(exact_law _).mp turn_law,fun u _ h => natural u h⟩

def sites : List Pt := [(false,a),(false,b),(false,c),(true,a),(true,b),(true,c)]

/-- Control: the previously displayed matrix does not reproduce. -/
def original (x y : Pt) : Rat :=
  match side x y, column x y with
  | true, true => 3
  | true, false => 0
  | false, true => -1
  | false, false => 2

theorem original_fails : square sites original ≠ original := by
  intro eq
  have h : square sites original (false,a) (false,a) = 18 := by decide +kernel
  rw [eq] at h
  exact (by decide +kernel : original (false,a) (false,a) ≠ 18) h

theorem original_scale : ∀ x y, original x y = 6 * K x y := by
  rintro ⟨s,i⟩ ⟨t,j⟩
  cases s <;> cases t <;> cases i <;> cases j <;> decide +kernel

theorem reproduce : square sites K = K := by
  funext x y
  rcases x with ⟨s,i⟩
  rcases y with ⟨t,j⟩
  cases s <;> cases t <;> cases i <;> cases j <;> decide +kernel

theorem unweighted : Reproduces sites K := by
  refine ⟨by decide +kernel,?_,reproduce⟩
  rintro ⟨s,i⟩
  cases s <;> cases i <;> decide +kernel

theorem gram (x y : Pt) : (sites.map (fun z => K x z * K y z)).sum = K x y := by
  have eq := congrFun (congrFun reproduce x) y
  unfold square at eq
  have same : (fun z => K x z * K y z) = (fun z => K x z * K z y) := by
    funext z
    rw [symmetric y z]
  rw [same]
  exact eq

theorem separated {x y : Pt} (h : ∀ z, Q x z ↔ Q y z) : x=y := by
  have hs : x.1=y.1 := by
    obtain ⟨j,hj⟩ : ∃ j, x.2 ≠ j := by
      cases x.2
      · exact ⟨b,by decide +kernel⟩
      · exact ⟨c,by decide +kernel⟩
      · exact ⟨a,by decide +kernel⟩
    exact ((h (x.1,j)).mp ⟨rfl,hj⟩).1.symm
  have hc : x.2=y.2 := by
    cases decEq x.2 y.2 with
    | isTrue eq => exact eq
    | isFalse ne => exact False.elim (((h y).mp ⟨hs,ne⟩).2 rfl)
  exact Prod.ext hs hc

theorem fork : Fork Q := ⟨(false,a),(false,b),(false,c),by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem common_unique {i j k l : Col}
    (ne : i≠j) (p : i≠k) (q : j≠k) (r : i≠l) (s : j≠l) : k=l := by
  cases i <;> cases j <;> cases k <;> cases l <;> first | rfl | contradiction

theorem no_box : ¬ Box Q := by
  rintro ⟨x,y,z,w,ne,diff,p,q,r,s⟩
  have ij : x.2 ≠ y.2 := fun eq => ne (Prod.ext (p.1.trans q.1.symm) eq)
  exact diff (Prod.ext (p.1.symm.trans r.1) (common_unique ij p.2 q.2 r.2 s.2))

private def next : Col → Col
  | a => b | b => c | c => a

theorem meets (e : Pt) : Q (e.1,next e.2) e := by
  cases e with | mk s i => cases s <;> cases i <;> decide +kernel

private theorem third (i j : Col) : ∃ k, i ≠ k ∧ j ≠ k := by
  cases i <;> cases j <;>
    first | exact ⟨a,by decide +kernel⟩ | exact ⟨b,by decide +kernel⟩ | exact ⟨c,by decide +kernel⟩

/-- Any neighbor of e shares a third neighbor with e. It cannot be
on e's radial. Yet the grid would require such a radial representative. -/
theorem no_grid (e f : Pt) : ¬ LeanPencils Q e f := by
  intro g
  obtain ⟨u,_,grid⟩ := g.cover (e.1,next e.2)
  have hit : Q u e := (grid.2.2.1 e (.inl rfl)).mpr (meets e)
  rcases grid.1 with eq|none
  · exact hit.2 (congrArg Prod.snd eq.symm)
  · obtain ⟨k,ek,uk⟩ := third e.2 u.2
    exact none ⟨(e.1,k),⟨rfl,ek⟩,hit.1,uk⟩

theorem fails_first (e f : Pt) : ¬ (Fork Q → LeanPencils Q e f) :=
  fun h => no_grid e f (h fork)

theorem fails_third (e f i : Pt) :
    ¬ (¬ Box Q → PencilMoves Q e f ∧ Reflection Q e f i ∧ Projection Q e f) :=
  fun h => no_grid e f (h no_box).1.grid

theorem no_pressure (e f i : Pt) : ¬ Pressure Q e f i :=
  fun p => fails_first e f p.1

#print axioms reads
#print axioms symmetric
#print axioms generated
#print axioms datum
#print axioms original_fails
#print axioms original_scale
#print axioms reproduce
#print axioms unweighted
#print axioms gram
#print axioms separated
#print axioms fork
#print axioms no_box
#print axioms no_grid
#print axioms fails_first
#print axioms fails_third
#print axioms no_pressure
end Concise.NativeIncidenceDiagram.SymmetryTest.Six

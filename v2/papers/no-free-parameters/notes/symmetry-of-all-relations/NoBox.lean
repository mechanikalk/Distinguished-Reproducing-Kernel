import NativePositiveSolution

/-! Two triangles meeting at one vertex, and an isolated origin.
The zero pattern separates the rows, contains a fork and has no box.
The failure of the third implication is visible before any limits. -/
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidenceDiagram.SymmetryTest.Path
open NativeIncidencePlane (Origin Radial Grid Same)
open LocalBook (Pressure)

inductive Pt where
  | isolated | hub | left | leftMate | right | rightMate
  deriving DecidableEq

def o := Pt.isolated
def e := Pt.left
def f := Pt.right
def i := Pt.leftMate

/-- A finite check by reduction in Lean's kernel. -/
private instance allPt (P : Pt → Prop) [∀ x, Decidable (P x)] : Decidable (∀ x, P x) :=
  decidable_of_iff
    (P .isolated ∧ P .hub ∧ P .left ∧ P .leftMate ∧ P .right ∧ P .rightMate)
    ⟨by
       rintro ⟨a,b,c,d,h,k⟩ x
       cases x <;> assumption,
     fun g => ⟨g _,g _,g _,g _,g _,g _⟩⟩

private def leftWing : Pt → Bool
  | .isolated => false
  | .hub => false
  | .left => true
  | .leftMate => true
  | .right => false
  | .rightMate => false

def K (x y : Pt) : Rat :=
  if x = y then 2
  else if x = o ∨ y = o then 1
  else if x = .hub ∨ y = .hub ∨ leftWing x = leftWing y then 0
  else 1

def Q (x y : Pt) := K x y = 0

def turn : Pt → Pt
  | .left => .leftMate
  | .leftMate => .left
  | .right => .rightMate
  | .rightMate => .right
  | .isolated => .isolated
  | .hub => .hub

theorem marks : e ≠ f ∧ e ≠ i ∧ f ≠ i := by decide
theorem diagonal : ∀ x, K x x = 2 := by decide
theorem nonzero : K e e ≠ 0 := by decide
theorem symmetric : ∀ x y, K x y = K y x := by decide
theorem turn_preserves : ∀ x y, K (turn x) (turn y) = K x y := by decide
theorem turn_twice : ∀ x, turn (turn x) = x := by decide
theorem moves : turn e ≠ e := by decide

/-- Match equal closed neighborhoods. Exchange the two members of a pair.
A singleton stays fixed. The rule uses only zero comparisons and equality. -/
def Twin {X : Type} (k : X → X → Rat) (x y : X) :=
  x ≠ y ∧ ∀ z, (z=x ∨ k x z=0) ↔ (z=y ∨ k y z=0)

def Step {X : Type} (k : X → X → Rat) (x y : X) :=
  Twin k x y ∨ (x=y ∧ ∀ z, ¬ Twin k x z)

theorem turn_iff : ∀ x y, Step K x y ↔ y = turn x := by
  unfold Step Twin
  decide

private theorem closed_map (g : Relabel Q Q) (x z : Pt) :
    (g.send z = g.send x ∨ Q (g.send x) (g.send z)) ↔ (z=x ∨ Q x z) :=
  or_congr ⟨fun h => g.inj h,congrArg g.send⟩ (g.respects x z).symm

private theorem twin_map (g : Relabel Q Q) (x y : Pt) :
    Twin K (g.send x) (g.send y) ↔ Twin K x y := by
  constructor
  · rintro ⟨ne,shape⟩
    exact ⟨fun h => ne (congrArg g.send h),fun z =>
      (closed_map g x z).symm.trans ((shape (g.send z)).trans (closed_map g y z))⟩
  · rintro ⟨ne,shape⟩
    refine ⟨fun h => ne (g.inj h),?_⟩
    intro w
    obtain ⟨z,rfl⟩ := g.onto w
    exact (closed_map g x z).trans ((shape z).trans (closed_map g y z).symm)

/-- Every automorphism of the incidence relation commutes with the update. -/
theorem turn_commutes (g : Relabel Q Q) (x : Pt) : g.send (turn x) = turn (g.send x) := by
  apply (turn_iff _ _).mp
  rcases (turn_iff x (turn x)).mpr rfl with paired|⟨same,no⟩
  · exact .inl ((twin_map g _ _).mpr paired)
  · refine .inr ⟨congrArg g.send same,?_⟩
    intro w
    obtain ⟨z,rfl⟩ := g.onto w
    exact fun h => no z ((twin_map g _ _).mp h)

private theorem other : ∀ x y, x ≠ y → ¬ Q x y → K x y = 1 := by
  unfold Q
  decide

theorem lift (g : Relabel Q Q) (x y : Pt) : K (g.send x) (g.send y) = K x y := by
  by_cases eq : x=y
  · subst y
    exact (diagonal _).trans (diagonal _).symm
  by_cases hit : K x y = 0
  · exact Eq.trans ((g.respects x y).mp hit) hit.symm
  exact (other _ _ (fun h => eq (g.inj h)) (fun h => hit ((g.respects x y).mpr h))).trans
    (other _ _ eq hit).symm

/-- Two marked rows distinguish the six columns by their pairs of readings. -/
theorem locate : ∀ x y, K e x = K e y → K f x = K f y → x=y := by decide

theorem fixes_two (g : Relabel Q Q) (ge : g.send e=e) (gf : g.send f=f) (x : Pt) :
    g.send x=x :=
  locate _ _ ((congrArg (fun t => K t (g.send x)) ge.symm).trans (lift g e x))
    ((congrArg (fun t => K t (g.send x)) gf.symm).trans (lift g f x))

theorem origin_iff : ∀ x, Origin Q x ↔ x=o := by
  unfold Origin Q
  decide

theorem separated : ∀ x y, (∀ z, Q x z ↔ Q y z) → x=y := by
  unfold Q
  decide

theorem fork : Fork Q := ⟨e,f,.hub,marks.1,rfl,rfl⟩

/-- When two different vertices have a shared neighbor, this vertex is forced. -/
private def common (x y : Pt) : Pt :=
  if x = .hub then turn y else if y = .hub then turn x else .hub

private theorem forced : ∀ x y z, x≠y → Q x z → Q y z → z=common x y := by
  unfold Q
  decide

theorem no_box : ¬ Box Q := by
  rintro ⟨x,y,z,w,xy,zw,xz,yz,xw,yw⟩
  exact zw ((forced x y z xy xz yz).trans (forced x y w xy xw yw).symm)

private theorem triangle : ∀ x y, Q x y → Q x (common x y) ∧ Q y (common x y) := by
  unfold Q
  decide

private theorem has_edge : ∀ x, x ≠ o → Q (if x = .hub then e else .hub) x := by
  unfold Q
  decide

/-- A neighbor of a point cannot be radial to it, since they complete a triangle. -/
private theorem radial_miss (x y : Pt) (r : Radial Q x y) : ¬ Q y x := by
  intro hit
  rcases r with eq|apart
  · have bad := (diagonal y).symm.trans (eq ▸ hit : K y y = 0)
    exact (by decide : (2:Rat) ≠ 0) bad
  · obtain ⟨yh,xh⟩ := triangle y x hit
    exact apart ⟨_,xh,yh⟩

theorem no_grid (a b : Pt) (ha : a ≠ o) : ¬ LeanPencils Q a b := by
  intro h
  obtain ⟨_,_,g⟩ := h.cover (if a = .hub then e else .hub)
  exact radial_miss _ _ g.1 ((g.2.2.1 a (.inl rfl)).mpr (has_edge a ha))

/-- When the first mark is the isolated origin, swapping the grid labels
would transport an edge to an edge at the isolated origin. -/
theorem no_grid_distinct (a b : Pt) (ab : a ≠ b) : ¬ LeanPencils Q a b := by
  by_cases zero : a=o
  · subst a
    intro h
    have empty := (origin_iff o).mpr rfl
    have all (x : Pt) : Radial Q o x := .inr (fun ⟨z,bad,_⟩ => empty z bad)
    have same : Same Q b b o := by
      intro z r
      exact ⟨fun hz => False.elim (radial_miss b z r ((symmetric z b).trans hz)),
        fun hz => False.elim (empty _ hz)⟩
    have grid {x y : Pt} (matchRows : Same Q b x y) : Grid Q o b x y x :=
      ⟨all x,all y,fun _ _ => Iff.rfl,o,y,⟨fun _ _ => Iff.rfl,same⟩,all y,
        fun _ _ => Iff.rfl,matchRows⟩
    let z : Pt := if b = .hub then e else .hub
    have edge : Q b z := (symmetric b z).trans (has_edge b (Ne.symm ab))
    have diag : Grid Q o b z z z := grid (fun _ _ => Iff.rfl)
    exact empty z (h.swap _ _ _ _ _ _ _ _ (grid same) diag
      (grid (fun _ rr => (same _ rr).symm)) diag (.inl empty) edge)
  · exact no_grid a b zero

theorem no_third (a b c : Pt) :
    ¬ (¬ Box Q → PencilMoves Q a b ∧ Reflection Q a b c ∧ Projection Q a b) := by
  intro h
  obtain ⟨m,r,_⟩ := h no_box
  exact no_grid a b (fun eq => m.unit_from_reflection r ((origin_iff a).mpr eq)) m.grid

theorem no_pressure (a b c : Pt) : ¬ Pressure Q a b c :=
  fun g => no_third a b c g.2.2

#print axioms turn_commutes
#print axioms lift
#print axioms locate
#print axioms fixes_two
#print axioms no_grid_distinct
#print axioms turn_preserves
#print axioms turn_iff
#print axioms origin_iff
#print axioms separated
#print axioms fork
#print axioms no_box
#print axioms no_grid
#print axioms no_third
#print axioms no_pressure
end Concise.NativeIncidenceDiagram.SymmetryTest.Path

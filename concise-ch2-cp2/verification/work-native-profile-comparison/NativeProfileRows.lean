import NativeProfileTransport

/-! Two points have the same observable name when the two grid labels
answer the same scalar questions. A name is compared by equivalence of
answers. No quotient type or equality of predicates is needed. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
variable {X Y Z : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {S : Z → Z → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y} {j k m : Z}
variable {t s : GaussianTerm}

def Matches (Q : X → X → Prop) (e f i x : X) (R : Y → Y → Prop) (a b c p : Y) :=
  ∃ u v r s, Grid Q e f u v x ∧ Grid R a b r s p ∧
    SameTests Q e f i u R a b c r ∧ SameTests Q e f i v R a b c s

theorem Matches.symm (g : Matches Q e f i x R a b c p) : Matches R a b c p Q e f i x := by
  obtain ⟨u,v,r,s,h,k,one,two⟩ := g
  exact ⟨r,s,u,v,k,h,one.symm,two.symm⟩

theorem Matches.trans {r : Z} (g : Matches Q e f i x R a b c p)
    (k' : Three R a b c) (d : Matches R a b c p S j k m r) : Matches Q e f i x S j k m r := by
  obtain ⟨u,v,u',v',gx,gp,one,two⟩ := g
  obtain ⟨_,_,t,w,gp',gr,three,four⟩ := d
  obtain ⟨rfl,rfl⟩ := k'.ground.2.moves.point_labels k'.ground.2.reflection gp gp'
  exact ⟨u,v,t,w,gx,gr,one.trans three,two.trans four⟩

theorem matches_iff_row (h : Three Q e f i) :
    Matches Q e f i x Q e f i y ↔ SameRow Q x y := by
  obtain ⟨_,moves,mirror,project,_⟩ := h.ground
  constructor
  · rintro ⟨_,_,_,_,gx,gy,one,two⟩
    exact (moves.row_labels mirror project h.no_box gx gy).mpr
      ⟨(axis_tests h gx.1 gy.1).mp one,(axis_tests h gx.2.1 gy.2.1).mp two⟩
  · intro same
    obtain ⟨u,v,gx⟩ := moves.grid.cover x
    obtain ⟨_,_,gy⟩ := moves.grid.cover y
    obtain ⟨rfl,rfl⟩ := (moves.row_labels mirror project h.no_box gx gy).mp same
    exact ⟨u,v,u,v,gx,gy,SameTests.refl _ _ _ _ _,SameTests.refl _ _ _ _ _⟩

theorem Matches.unique (g : Matches Q e f i x R a b c p)
    (h : Three Q e f i) (l : Three R a b c) (d : Matches Q e f i x R a b c q) :
    SameRow R p q := (matches_iff_row l).mp (g.symm.trans h d)

theorem Marked.matches {g : Relabel Q R} (mg : Marked g e f i a b c)
    (h : Three Q e f i) (x : X) : Matches Q e f i x R a b c (g.send x) := by
  obtain ⟨u,v,grid⟩ := h.ground.2.moves.grid.cover x
  obtain ⟨rfl,rfl,rfl⟩ := mg
  exact ⟨u,v,g.send u,g.send v,grid,(g.grid e f u v x).mp grid,
    tests_map _ _ _ _ _,tests_map _ _ _ _ _⟩

theorem unique_rows (h : Three Q e f i) (k : Three R a b c) {g d : Relabel Q R}
    (mg : Marked g e f i a b c) (md : Marked d e f i a b c) (x : X) :
    SameRow R (g.send x) (d.send x) :=
  (mg.matches h x).unique h k (md.matches h x)

theorem matches_iff_image (h : Three Q e f i) (k : Three R a b c)
    {g : Relabel Q R} (mg : Marked g e f i a b c) :
    Matches Q e f i x R a b c p ↔ SameRow R (g.send x) p :=
  ⟨fun match' => (mg.matches h x).unique h k match',
    fun same => (mg.matches h x).trans k ((matches_iff_row k).mpr same)⟩

theorem stable_iff_exact (h : Three Q e f i) :
    StableEquality X ↔ ∀ x y, Matches Q e f i x Q e f i y → x=y :=
  ⟨fun stable x y k => stable x y ((h.row_equivalence _ _).mp ((matches_iff_row h).mp k)),
    fun one x y eq => one x y ((matches_iff_row h).mpr ((h.row_equivalence _ _).mpr eq))⟩

theorem unique_points (h : Three Q e f i) (k : Three R a b c) (stable : StableEquality Y)
    {g d : Relabel Q R} (mg : Marked g e f i a b c) (md : Marked d e f i a b c) (x : X) :
    g.send x=d.send x :=
  stable _ _ ((k.row_equivalence _ _).mp (unique_rows h k mg md x))

#print axioms matches_iff_row
#print axioms unique_rows
#print axioms matches_iff_image
#print axioms stable_iff_exact
#print axioms unique_points
end Concise.NativeIncidenceDiagram.LocalBook.Profile

import NativeProfileRows

/-! Once the two pencil marks are fixed, the image of the imaginary
mark determines the entire radial action and every grid row. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Opposite Conjugate)
variable {X : Type} {Q : X → X → Prop} {e f i j : X} {g r : Relabel Q Q}

def Agreement (e : X) (g r : Relabel Q Q) :=
  (∀ x, Radial Q e x → g.send x=r.send x) ∧ ∀ x, SameRow Q (g.send x) (r.send x)

theorem Agreement.points (u : Agreement e g r) (h : Three Q e f i)
    (stable : StableEquality X) (x : X) : g.send x=r.send x :=
  stable _ _ ((h.row_equivalence _ _).mp (u.2 x))

private theorem agree (h : Three Q e f i) (k : Three Q e f j)
    (mg : Marked g e f i e f j) (mr : Marked r e f i e f j) : Agreement e g r :=
  ⟨fun _ => unique_axis k mg mr,unique_rows h k mg mr⟩

/-- The same branch works for all radial points and all rows at once. -/
theorem action_cases (h : Three Q e f i) (re : r.send e=e) (rf : r.send f=f)
    (neg : Opposite Q e f i (r.send i)) (ge : g.send e=e) (gf : g.send f=f) :
    Agreement e g (identityRelabel Q) ∨ Agreement e g r := by
  obtain ⟨j,m,_,opp,_,minus,roots,marks⟩ := h.orientations
  have rj : r.send i=j := term_single h (t:=.neg .imag) ⟨i,rfl,neg⟩ ⟨i,rfl,opp⟩
  have op := (g.opposite e f e m).mp minus
  have sq := (g.times e f i i m).mp ((roots i).mpr (.inl rfl))
  rw [ge,gf] at op sq
  have gm : g.send m=m := term_single h (t:=.neg .one) ⟨e,rfl,op⟩ ⟨e,rfl,minus⟩
  rw [gm] at sq
  rcases (roots _).mp sq with fix|flip
  · exact .inl (agree h h ⟨ge,gf,fix⟩ ⟨rfl,rfl,rfl⟩)
  · exact .inr (agree h ((marks j).mpr (.inr rfl)) ⟨ge,gf,flip⟩ ⟨re,rf,rj⟩)

theorem point_cases (h : Three Q e f i) (stable : StableEquality X)
    (re : r.send e=e) (rf : r.send f=f) (neg : Opposite Q e f i (r.send i))
    (ge : g.send e=e) (gf : g.send f=f) :
    (∀ x, g.send x=x) ∨ ∀ x, g.send x=r.send x :=
  (action_cases h re rf neg ge gf).imp (fun u => u.points h stable) (fun u => u.points h stable)

theorem two_actions (h : Three Q e f i) :
    ∃ d r : Relabel Q Q, (∀ x, d.send x=x) ∧ r.send e=e ∧ r.send f=f ∧
      Opposite Q e f i (r.send i) ∧ (∀ x y, Conjugate Q e f x y → r.send x=y) ∧
      d.send i≠r.send i ∧ ¬ SameRow Q (d.send i) (r.send i) ∧
      ∀ g : Relabel Q Q, g.send e=e → g.send f=f → Agreement e g d ∨ Agreement e g r := by
  obtain ⟨_,moves,mirror,_,_⟩ := h.ground
  have ho := mirror.origin
  obtain ⟨r,re,rf,neg,test⟩ := mirror
  have ne := h.opposite_distinct neg
  exact ⟨identityRelabel Q,r,fun _ => rfl,re,rf,neg,
    fun x y c => ((Reflection.graph moves.grid ho moves.make r re test x y).mp c).2.symm,
    ne,fun same => (h.row_equivalence _ _).mp same ne,fun _ => action_cases h re rf neg⟩

#print axioms Agreement.points
#print axioms action_cases
#print axioms point_cases
#print axioms two_actions
end Concise.NativeIncidenceDiagram.LocalBook.Profile

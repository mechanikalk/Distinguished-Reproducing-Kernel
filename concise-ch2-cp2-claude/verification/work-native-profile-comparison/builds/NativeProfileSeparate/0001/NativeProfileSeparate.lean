import NativeProfileProbe
import NativeProfileTerms

/-! The inverse of zero cannot be drawn. Supplying that instruction to
the second slot isolates exact coincidence even before knowing positivity.
For the other slot separation of limits needs a single existing stream. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
variable {X Y Z : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {S : Z → Z → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y} {j k m : Z}
variable {t s : GaussianTerm}

theorem no_inverse_zero (h : Three Q e f i)
    (d : GaussianTerm.Draw Q e f i (.inv .zero) x) : False := by
  obtain ⟨_,moves,mirror,project,_⟩ := h.ground
  obtain ⟨u,hu,prod⟩ := d
  exact (moves.factors_nonzero mirror project prod (moves.unit_from_reflection mirror)).1 hu

theorem exact_test (h : Three Q e f i) :
    Window Q e f i x t (.inv .zero) ↔ t.Draw Q e f i x := by
  constructor
  · rintro ⟨u,term,eq|⟨_,_,_,_,_,_,_,_,_,impossible⟩⟩
    · exact eq ▸ term
    · exact False.elim (no_inverse_zero h impossible)
  · exact fun draw => ⟨x,draw,.inl rfl⟩

theorem same_sample (h : Three Q e f i) (du : t.Draw Q e f i u)
    (move : ∀ t s, Window Q e f i x t s → Window Q e f i y t s)
    {code : GaussianCode} (small : u=x ∨ PointWithin Q e f i u x code) :
    u=y ∨ PointWithin Q e f i u y code := by
  rcases small with rfl|⟨d,A,w,B,r,diff,na,nb,sum,s,eval,ds⟩
  · exact .inl (term_single h du ((exact_test h).mp (move _ _ ((exact_test h).mpr du))))
  have seen := move t s ⟨u,du,.inr ⟨d,A,w,B,r,diff,na,nb,sum,ds⟩⟩
  obtain ⟨v,dv,near⟩ := seen
  obtain rfl := term_single h du dv
  rcases near with eq|⟨d',a',w',b',r',sub,g,l,add,dr⟩
  · exact .inl eq
  · exact .inr ⟨_,_,_,_,_,sub,g,l,add,s,eval,dr⟩

theorem reached_equal (h : Three Q e f i) (reached : PointReached Q e f i x)
    (move : ∀ t s, Window Q e f i x t s → Window Q e f i y t s) : x=y := by
  obtain ⟨_,moves,mirror,_,tests⟩ := h.ground
  obtain ⟨o,ho⟩ := mirror.origin
  obtain ⟨a,g⟩ := reached
  obtain ⟨c,encoded,_⟩ := g.1
  have limit : PointTends Q e f i a y := by
    intro code pos
    obtain ⟨M,many⟩ := g.2 code pos
    refine ⟨M,fun n hn => ?_⟩
    obtain ⟨t,_,draw⟩ := encoded n
    exact same_sample h draw move (many n hn)
  have axis (n : Nat) : Radial Q e (a n) := by
    obtain ⟨t,_,draw⟩ := encoded n
    exact term_axis h draw
  exact (tests.separate moves ho (zero_rapid h ho) g limit axis).2

theorem axis_tests (h : Three Q e f i) (rx : Radial Q e x) (ry : Radial Q e y) :
    SameTests Q e f i x Q e f i y ↔ x=y := by
  refine ⟨fun tests => ?_,fun eq => eq ▸ SameTests.refl Q e f i x⟩
  obtain ⟨_,moves,mirror,project,limits⟩ := h.ground
  rcases moves.origin_split mirror rx with hx|hx
  · exact moves.zero_unique hx (tests.1.mp hx)
  obtain ⟨z,rz,hit⟩ := moves.radial_hit mirror project rx hx
  rcases limits.hit x z rx rz hit with left|right
  · exact reached_equal h left (fun t s => (tests.2.1 t s).mp)
  have hy : ¬ Origin Q y := fun oy => hx (tests.1.mpr oy)
  obtain ⟨w,rw,other⟩ := moves.radial_hit mirror project ry hy
  have same : z=w := reached_equal h right (fun t s near =>
    (polar_window_iff h ry rw other).mp ((tests.2.2 t s).mp ((polar_window_iff h rx rz hit).mpr near)))
  exact polar_single h rz rx ry (moves.grid.reverse _ _ rz hit)
    (moves.grid.reverse _ _ rz (same.symm ▸ other))

#print axioms exact_test
#print axioms same_sample
#print axioms reached_equal
#print axioms axis_tests
end Concise.NativeIncidenceDiagram.LocalBook.Profile

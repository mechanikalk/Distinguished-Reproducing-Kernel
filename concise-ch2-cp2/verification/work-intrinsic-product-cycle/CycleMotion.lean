import RangeReturn

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release Temperature

open NativeIncidencePlane (Power Numeral)
variable {i j : Nat} {h k l : X}

/-- Multiplying both arguments by the same unit scalar leaves the ordered
    pairing unchanged. No choice of a representative on a ray is needed. -/
theorem rotate_pair (p : Spine Q e f o) (ab : Abelian Q e f)
    (adj : Adjoint Q e f x y) (mul : Times Q e f x y e)
    (sa : ProjectiveScale Q e x a b) (sc : ProjectiveScale Q e x c d) (t : X) :
    Projective.pairing Q e a c t ↔ Projective.pairing Q e b d t := by
  have nx : x ≠ o := by
    intro h
    subst x
    exact p.unit (p.incidence.rays.single (p.times_zero_left adj.1) mul ▸ p.origin)
  obtain ⟨_,ma,mo,mx,mab⟩ := ((point_scale p _ _ _).mpr sa).resolve_left (fun h => nx h.1)
  obtain ⟨_,mc,no,ny,mcd⟩ := ((point_scale p _ _ _).mpr sc).resolve_left (fun h => nx h.1)
  have keep {z : X} (pair : Projective.pairing Q e a c z) : Projective.pairing Q e b d z := by
    obtain ⟨_,xz⟩ := p.product adj.radial pair.1
    exact pair_move p ma mc mo no mx ny adj mab mcd pair xz (p.inverse_undo_right mul (ab xz))
  refine ⟨keep,?_⟩
  intro pair
  obtain ⟨_,_,left,_⟩ := pair_value p a c
  exact pair_unique p (keep left) pair ▸ left

/-- The quarter turn covers the entire table in both directions.
    The output is the same label, even for a mixed comparison. -/
theorem reproduces (law : ReturnsAt K e f o) (adj : Adjoint (Links K) e f x y)
    (mul : Times (Links K) e f x y e) (zero : Plus (Links K) e f x y o) :
    (∀ a, ∃ b, ProjectiveScale (Links K) e x a b) ∧
    (∀ b, ∃ a, ProjectiveScale (Links K) e x a b) ∧
    ∀ a b c d t, ProjectiveScale (Links K) e x a b →
      ProjectiveScale (Links K) e x c d → (K a c t ↔ K b d t) := by
  obtain ⟨p,anc,ab,ag⟩ := Release.geometry law
  obtain ⟨_,bridge,radial,ex,_⟩ := (phase_image_iff p anc).mpr ⟨y,adj,mul,zero⟩
  have par := phase_parallel p bridge radial
  refine ⟨scale_full p adj.radial,?_,?_⟩
  · intro b
    obtain ⟨a,h⟩ := bridge.right b
    exact ⟨a,move_scale p par (p.bridge_pin bridge) ex h⟩
  intro a b c d t sa sc
  refine (ag _ _ _).trans (Iff.trans ?_ (ag _ _ _).symm)
  exact exists_congr fun _ => and_congr
    (exists_congr fun z => and_congr (rotate_pair p ab adj mul sa sc z) Iff.rfl) Iff.rfl

/-- Two turns are exactly the intrinsic additive opposite. -/
theorem twice_iff (law : ReturnsAt K e f o) (adj : Adjoint (Links K) e f x y)
    (mul : Times (Links K) e f x y e) (zero : Plus (Links K) e f x y o) :
    (∃ b, ProjectiveScale (Links K) e x a b ∧ ProjectiveScale (Links K) e x b c) ↔
      IntrinsicSum (Links K) a c o := by
  obtain ⟨p,_,ab,_⟩ := Release.geometry law
  have op := Seed.moves p.incidence p.moves
  have twice {b d : X} (sa : ProjectiveScale (Links K) e x a b)
      (sb : ProjectiveScale (Links K) e x b d) : IntrinsicSum (Links K) a d o := by
    obtain ⟨_,_,ga⟩ := p.cover a
    obtain ⟨_,_,xi,xj,gb⟩ := scaled_axes p ga sa
    obtain ⟨_,_,xxi,xxj,gd⟩ := scaled_axes p gb sb
    have h := p.right_dist zero xxi (p.inverse_undo (ab mul) xi) (p.times_zero_left (product_axis xi))
    have k := p.right_dist zero xxj (p.inverse_undo (ab mul) xj) (p.times_zero_left (product_axis xj))
    exact (p.incidence.intrinsic_sum p.moves _ _ _).mp
      ⟨_,_,_,_,_,_,ga,gd,op.commute p.origin h,op.commute p.origin k,p.row_zero (zero_axis p.origin)⟩
  refine ⟨fun ⟨_,sa,sb⟩ => twice sa sb,?_⟩
  intro neg
  obtain ⟨b,sa⟩ := scale_full p adj.radial a
  obtain ⟨d,sb⟩ := scale_full p adj.radial b
  have dc := (negate_square p d c).mp ⟨a,negate_reverse p (twice sa sb),neg⟩
  obtain ⟨rx,m,w,dm,me,mb,wd⟩ := sb
  exact ⟨b,sa,rx,m,w,dm,me,mb,fun t => (wd t).trans (dc t)⟩

/-- A four-step path reaches precisely the original incidence row.
    In particular a path ending at the very starting point exists. -/
theorem four_iff (law : ReturnsAt K e f o) (adj : Adjoint (Links K) e f x y)
    (mul : Times (Links K) e f x y e) (zero : Plus (Links K) e f x y o) :
    (∃ b c d, ProjectiveScale (Links K) e x a b ∧ ProjectiveScale (Links K) e x b c ∧
      ProjectiveScale (Links K) e x c d ∧ ProjectiveScale (Links K) e x d t) ↔
      SameRow (Links K) a t := by
  have p := (Release.geometry law).1
  refine Iff.trans ?_ (negate_square p a t)
  constructor
  · rintro ⟨b,c,d,sa,sb,sc,sd⟩
    exact ⟨c,(twice_iff law adj mul zero).mp ⟨b,sa,sb⟩,(twice_iff law adj mul zero).mp ⟨d,sc,sd⟩⟩
  rintro ⟨c,ac,ct⟩
  obtain ⟨b,sa,sb⟩ := (twice_iff law adj mul zero).mpr ac
  obtain ⟨d,sc,sd⟩ := (twice_iff law adj mul zero).mpr ct
  exact ⟨b,c,d,sa,sb,sc,sd⟩

theorem half_moves (law : ReturnsAt K e f o) (adj : Adjoint (Links K) e f x y)
    (mul : Times (Links K) e f x y e) (zero : Plus (Links K) e f x y o)
    (na : ¬ Origin (Links K) a) (sa : ProjectiveScale (Links K) e x a b)
    (sb : ProjectiveScale (Links K) e x b c) : ¬ SameRow (Links K) a c := by
  obtain ⟨p,anc,ab,_⟩ := Release.geometry law
  obtain ⟨_,_,ga⟩ := p.cover a
  obtain ⟨_,_,xi,xj,gb⟩ := scaled_axes p ga sa
  have back : ProjectiveScale (Links K) e y b a :=
    (p.incidence.projective_scale p.moves _ _ _).mpr
      ⟨adj.1,_,_,_,_,gb,p.inverse_undo (ab mul) xi,p.inverse_undo (ab mul) xj,ga⟩
  have nb : ¬ Origin (Links K) b := by
    intro hb
    have bo := p.pin hb
    subst b
    exact na ((padded_scale p back).symm ▸ p.origin)
  intro ac
  obtain ⟨ry,m,w,dm,me,mb,wa⟩ := back
  exact phase_distinct p anc adj mul zero
    (fixed_scale p nb sb ⟨ry,m,w,dm,me,mb,fun t => (wa t).trans (ac t)⟩)

#print axioms rotate_pair
#print axioms reproduces
#print axioms twice_iff
#print axioms four_iff
#print axioms half_moves
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle

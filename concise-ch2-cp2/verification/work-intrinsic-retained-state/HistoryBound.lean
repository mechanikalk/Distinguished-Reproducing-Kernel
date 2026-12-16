import HistoryMass
import HistoryTelescope


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release Temperature

open NativeIncidencePlane (Power Numeral)
variable {i j : Nat} {h k l : X}

variable {S : X → Prop} {R : X → X → Prop} {n : Nat}

theorem budget (law : ReturnsAt K e f o) (hj : 1 ≤ j) (ji : j ≤ i)
    (r : Temperature.Response K e f x i j w) :
    ∃ d h, K x x d ∧ SquareValue (Links K) e f w ∧
      Times (Links K) e f w d h ∧ NormBelow (Links K) e f h e := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  obtain ⟨sw,d,u,v,row,hd,hw,bal⟩ := r
  obtain ⟨sd,ed,_⟩ := diagonal law row
  obtain ⟨h,wd⟩ := p.product (norm_square_fixed p sw).1 (norm_square_fixed p sd).1
  exact ⟨d,h,row,sw,wd,rational_envelope p anc ab sd sw ed ji hj hd hw bal h wd⟩

/-- A comparison at x consumes at most the difference of the consecutive
    reciprocals. An absent label consumes zero. -/
theorem carry (law : ReturnsAt K e f o) (mx : Mark (Links K) e x) (nx : ¬ Origin (Links K) x)
    (inc : Plus (Links K) e f x e y) (ix : Times (Links K) e f x a e)
    (iy : Times (Links K) e f y b e)
    (bd : ∃ d h, K x x d ∧ SquareValue (Links K) e f w ∧
      Times (Links K) e f w d h ∧ NormBelow (Links K) e f h e)
    (add : Plus (Links K) e f r w s)
    (lim : ∃ u, Plus (Links K) e f r a u ∧ NormBelow (Links K) e f u t) :
    ∃ v, Plus (Links K) e f s b v ∧ NormBelow (Links K) e f v t := by
  obtain ⟨p,anc,_,_⟩ := geometry law
  have op := Seed.moves p.incidence p.moves
  have rb := (product_axes iy).2
  have rw := ((p.incidence.projective_plus p.moves _ _ _).mpr add).2.1
  obtain ⟨q,bw⟩ := op.sum_exists p.origin rb rw
  obtain ⟨v,sb⟩ := op.sum_exists p.origin add.1 rb
  obtain ⟨u,ra,ut⟩ := lim
  have rq := add_chain p add (op.commute p.origin bw) sb
  exact ⟨v,sb,norm_trans p anc ((norm_add_iff p rq ra).mpr
    (telescope law mx nx inc ix iy bd bw)) ut⟩

theorem inverse_mark (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f) (n : Nat) :
    ∃ x a, Numeral Q e f (n+1) x ∧ Times Q e f x a e ∧
      SquareValue Q e f a ∧ ¬ Origin Q a := by
  obtain ⟨x,ix,mx,_⟩ := index_value p (n+1)
  obtain ⟨sx,nx⟩ := index_positive p anc ix (Nat.succ_le_succ (Nat.zero_le n))
  obtain ⟨a,_,na,xa,_⟩ := p.two_sided_inverse mx.radial nx
  exact ⟨x,a,ix,xa,square_inverse p (unit_central ab) sx xa,na⟩

/-- The unused reciprocal remains positive at every finite cutoff. -/
theorem bound_from (law : ReturnsAt K e f o)
    (allow : ∀ x w, R x w → ∃ d h, K x x d ∧ SquareValue (Links K) e f w ∧
      Times (Links K) e f w d h ∧ NormBelow (Links K) e f h e)
    (start : ∀ z x a, PartialSum (Links K) e f R S n z → Numeral (Links K) e f (n+1) x →
      Times (Links K) e f x a e → ∃ u, Plus (Links K) e f z a u ∧ NormBelow (Links K) e f u t)
    (sum : Mass (Links K) e f R S z) : NormLess (Links K) e z t := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  have op := Seed.moves p.incidence p.moves
  have run (j : Nat) (le : n ≤ j) (s y b : X) (ss : PartialSum (Links K) e f R S j s)
      (hy : Numeral (Links K) e f (j+1) y) (iy : Times (Links K) e f y b e) :
      ∃ v, Plus (Links K) e f s b v ∧ NormBelow (Links K) e f v t := by
    induction le generalizing s y b with
    | refl => exact start s y b ss hy iy
    | @step l _ ih =>
      obtain ⟨x,hx,add⟩ := ss
      obtain ⟨x',hx',inc⟩ := hy
      obtain ⟨_,_,mx,only⟩ := index_value p (l+1)
      obtain rfl := (only _ hx).trans (only _ hx').symm
      have mx : Mark (Links K) e x := (only _ hx).symm ▸ mx
      obtain ⟨_,nx⟩ := index_positive p anc hx (Nat.succ_le_succ (Nat.zero_le l))
      obtain ⟨a,_,_,ix,_⟩ := p.two_sided_inverse mx.radial nx
      rcases add with ⟨_,r,w,sr,rw,rs⟩|⟨_,sr⟩
      · exact carry law mx nx inc ix iy (allow x w rw) rs (ih r x a sr hx ix)
      have lim := ih s x a sr hx ix
      obtain ⟨u,su,_⟩ := lim
      have lim := ih s x a sr hx ix
      have rs := ((p.incidence.projective_plus p.moves _ _ _).mpr su).1
      obtain ⟨d,_,row,_⟩ := Release.rises law x
      have rd := (norm_square_fixed p (diagonal law row).1).1
      exact carry law mx nx inc ix iy
        ⟨d,o,row,nonnegative p anc (Mark.zero p.origin),p.times_zero_left rd,
          ⟨e,unit_square p,op.commute p.origin (op.plus_zero (.inl rfl) p.origin)⟩⟩
        (op.plus_zero rs p.origin) lim
  obtain ⟨i,ci,si⟩ := sum
  have finish (j : Nat) (le : n ≤ j) (sj : PartialSum (Links K) e f R S j z) :
      NormLess (Links K) e z t := by
    obtain ⟨x,a,hx,ix,sa,na⟩ := inverse_mark p anc ab j
    obtain ⟨u,add,ut⟩ := run j le z x a sj hx ix
    exact norm_strict_left p anc ⟨(norm_test p anc _ _).mpr ⟨a,sa,add⟩,
      (norm_strict p add).mpr na⟩ ut
  rcases Nat.le_total n i with le|le
  · exact finish i le si
  exact finish n (Nat.le_refl _) (pad p anc ci si le)

#print axioms budget
#print axioms carry
#print axioms inverse_mark
#print axioms bound_from
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History

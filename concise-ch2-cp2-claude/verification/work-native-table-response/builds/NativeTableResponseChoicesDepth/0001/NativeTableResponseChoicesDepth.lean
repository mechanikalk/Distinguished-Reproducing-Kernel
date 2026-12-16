import NativeTableResponsePath
import NativeTableResponseTimed

/-! The second point of a path is a run of the identity motions.
Its stopping value fixes the length independently of the orders chosen
on the first coordinate. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Plus Times)
open Projective (Mark)
variable {X : Type} {Q : X → X → Prop} {K : X → X → X → Prop}
variable {e f o x y z w t : X}
variable {U V : X → X → Prop} {h l : X}

theorem Path.clock (r : Path Q e U V z t) : Run Q e Eq Eq t t :=
  r (fun _ b => Run Q e Eq Eq b b) (start Q e Eq Eq)
    (fun _ _ _ _ prev _ tick => prev.next tick tick)

theorem Path.next (r : Path Q e U V x y)
    (u : Advance Q e U V x z ∨ Advance Q e V U x z) (s : Advance Q e Eq Eq y t) :
    Path Q e U V z t :=
  fun P init step => step x y z t (r P init step) u s

theorem Path.cases (r : Path Q e U V z t) : (z=e ∧ t=e) ∨
    ∃ x y, Path Q e U V x y ∧ (Advance Q e U V x z ∨ Advance Q e V U x z) ∧
      Advance Q e Eq Eq y t := by
  let Last := fun a b => (a=e ∧ b=e) ∨ ∃ x y, Path Q e U V x y ∧
    (Advance Q e U V x a ∨ Advance Q e V U x a) ∧ Advance Q e Eq Eq y b
  suffices g : Path Q e U V z t ∧ Last z t from g.2
  exact r (fun a b => Path Q e U V a b ∧ Last a b)
    ⟨(start Q e U V).path,.inl ⟨rfl,rfl⟩⟩
    (fun _ _ _ _ g u v => ⟨g.1.next u v,.inr ⟨_,_,g.1,u,v⟩⟩)

variable (p : Spine Q e f o) (a : Anchor Q e) (two : Plus Q e f e e h)
include p a two

theorem Path.initial (r : Path Q e U V z e) : z=e := by
  rcases r.cases with ⟨eq,_⟩|⟨_,_,prev,_,adv⟩
  · exact eq
  · have m := prev.clock.mark p
    exact (marked_double_ne_unit p (no_return p a) two m ((depth_advance p two m).mp adv)).elim

theorem path_step (mx : Mark Q e x) (prod : Times Q e f x h t) :
    Path Q e U V z t ↔
      ∃ w, Path Q e U V w x ∧ (Advance Q e U V w z ∨ Advance Q e V U w z) := by
  refine ⟨fun r => ?_,fun ⟨_,g,u⟩ => g.next u ((depth_advance p two mx).mpr prod)⟩
  rcases r.cases with ⟨_,te⟩|⟨w,y,prev,m,n⟩
  · exact (marked_double_ne_unit p (no_return p a) two mx (te ▸ prod)).elim
  · have nh := no_return p a (depth_unit p) ((p.incidence.projective_plus p.moves _ _ _).mpr two)
    have eq := p.cancel_right nh ((depth_advance p two (prev.clock.mark p)).mp n) prod
    exact ⟨w,eq ▸ prev,m⟩

theorem path_one : Path Q e U V z h ↔ Advance Q e U V e z ∨ Advance Q e V U e z := by
  apply (path_step p a two (depth_unit p) (p.unit_left two.1)).trans
  exact ⟨fun ⟨_,r,u⟩ => r.initial p a two ▸ u,fun u => ⟨e,(start Q e U V).path,u⟩⟩

theorem path_three (sq : Times Q e f h h l) (cu : Times Q e f l h t) :
    Path Q e U V z t ↔ ∃ i j, (Advance Q e U V e i ∨ Advance Q e V U e i) ∧
      (Advance Q e U V i j ∨ Advance Q e V U i j) ∧
      (Advance Q e U V j z ∨ Advance Q e V U j z) := by
  have mh := mark_add p (depth_unit p) (depth_unit p) two
  apply (path_step p a two (mark_mul p mh mh sq) cu).trans
  constructor
  · rintro ⟨j,r,w⟩
    obtain ⟨i,g,v⟩ := (path_step p a two mh sq).mp r
    exact ⟨i,j,(path_one p a two).mp g,v,w⟩
  · rintro ⟨i,j,u,v,w⟩
    exact ⟨j,(path_step p a two mh sq).mpr ⟨i,(path_one p a two).mpr u,v⟩,w⟩

#print axioms Path.clock
#print axioms Path.next
#print axioms Path.cases
#print axioms Path.initial
#print axioms path_step
#print axioms path_one
#print axioms path_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction

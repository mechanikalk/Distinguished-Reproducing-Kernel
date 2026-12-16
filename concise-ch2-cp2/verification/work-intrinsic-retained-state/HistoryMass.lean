import HistoryGrowth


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

/-- Sum over the marks 0 through n. A label contributes once, independent of
    how many ordered pairs produce it. -/
def PartialSum (Q : X → X → Prop) (e f : X) (R : X → X → Prop) (S : X → Prop) :
    Nat → X → Prop :=
  Nat.rec (motive := fun _ => X → Prop)
    (fun z => ∃ x, Origin Q x ∧ ((S x ∧ R x z) ∨ (¬ S x ∧ Origin Q z)))
    (fun n prev z => ∃ x, Numeral Q e f (n+1) x ∧
      ((S x ∧ ∃ a w, prev a ∧ R x w ∧ Plus Q e f a w z) ∨ (¬ S x ∧ prev z)))

def Covers (Q : X → X → Prop) (e f : X) (S : X → Prop) (n : Nat) : Prop :=
  ∀ x, S x → ∃ i, i ≤ n ∧ Numeral Q e f i x

def Mass (Q : X → X → Prop) (e f : X) (R : X → X → Prop) (S : X → Prop) (z : X) : Prop :=
  ∃ n, Covers Q e f S n ∧ PartialSum Q e f R S n z

def Layer (K : X → X → X → Prop) (n : Nat) (x : X) : Prop :=
  Growth.Stage K (n+1) x ∧ ¬ Growth.Stage K n x

theorem numbered (p : Spine Q e f o) (mk : Mark Q e x) : ∃ i, Numeral Q e f i x := by
  refine mk.induction (fun t => ∃ i, Numeral Q e f i t) (fun _ ht => ⟨0,ht⟩) ?_
  rintro a b _ ⟨n,ih⟩ add
  exact ⟨n+1,a,ih,(p.incidence.projective_plus p.moves _ _ _).mp add⟩

theorem stage_cover (law : ReturnsAt K e f o) (n : Nat) :
    ∃ i, Covers (Links K) e f (Growth.Stage K n) i := by
  obtain ⟨p,anc,_⟩ := geometry law
  obtain ⟨m,sm,top⟩ := stage_max law n
  obtain ⟨i,hi⟩ := numbered p (top m sm).1
  refine ⟨i,?_⟩
  intro x sx
  obtain ⟨j,hj⟩ := numbered p (top x sx).1
  refine ⟨j,Nat.le_of_not_gt ?_,hj⟩
  intro gt
  have lt := (index_order p anc hi hj).mpr gt
  exact lt.2 (norm_antisymm p ((norm_test p anc _ _).mp lt.1) (top x sx).2)

theorem pad (p : Spine Q e f o) (anc : Anchor Q e) (cov : Covers Q e f S i)
    (sum : PartialSum Q e f R S i z) (le : i ≤ j) : PartialSum Q e f R S j z := by
  induction le with
  | refl => exact sum
  | @step j hj ih =>
    obtain ⟨x,hx,_⟩ := index_value p (j+1)
    refine ⟨x,hx,.inr ⟨?_,ih⟩⟩
    intro sx
    obtain ⟨k,hk,num⟩ := cov x sx
    exact ((index_order p anc num hx).mpr (Nat.succ_le_succ (Nat.le_trans hk hj))).2 rfl

theorem partial_unique (p : Spine Q e f o) (single : ∀ x a b, R x a → R x b → a=b)
    (sa : PartialSum Q e f R S n a) (sb : PartialSum Q e f R S n b) : a=b := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨x,hx,ha⟩ := sa
    obtain ⟨y,hy,hb⟩ := sb
    obtain rfl := p.pin hx
    obtain rfl := p.pin hy
    rcases ha with ⟨sx,wa⟩|⟨nx,oa⟩ <;> rcases hb with ⟨sy,wb⟩|⟨ny,ob⟩
    · exact single _ _ _ wa wb
    · exact (ny sx).elim
    · exact (nx sy).elim
    exact (p.pin oa).trans (p.pin ob).symm
  | succ n ih =>
    obtain ⟨x,hx,ha⟩ := sa
    obtain ⟨y,hy,hb⟩ := sb
    obtain ⟨_,_,_,only⟩ := index_value p (n+1)
    obtain rfl := (only _ hx).trans (only _ hy).symm
    rcases ha with ⟨sx,c,w,sc,rw,ac⟩|⟨nx,oa⟩ <;> rcases hb with ⟨sy,d,v,sd,rv,bd⟩|⟨ny,ob⟩
    · obtain rfl := ih sc sd
      obtain rfl := single _ _ _ rw rv
      exact p.incidence.single p.moves ac bd
    · exact (ny sx).elim
    · exact (nx sy).elim
    exact ih oa ob

theorem mass_unique (p : Spine Q e f o) (anc : Anchor Q e)
    (single : ∀ x a b, R x a → R x b → a=b)
    (sa : Mass Q e f R S a) (sb : Mass Q e f R S b) : a=b := by
  obtain ⟨i,ci,hi⟩ := sa
  obtain ⟨j,cj,hj⟩ := sb
  rcases Nat.le_total i j with le|le
  · exact partial_unique p single (pad p anc ci hi le) hj
  exact partial_unique p single hi (pad p anc cj hj le)

theorem mass_exists (law : ReturnsAt K e f o) (k : Nat)
    (test : ∀ x, Radial (Links K) e x → S x ∨ ¬ S x) (cov : ∃ i, Covers (Links K) e f S i) :
    ∃ z, Mass (Links K) e f (fun x w => Weight K e f x k w) S z ∧
      ∀ a, Mass (Links K) e f (fun x w => Weight K e f x k w) S a → a=z := by
  obtain ⟨p,anc,_⟩ := geometry law
  have op := Seed.moves p.incidence p.moves
  obtain ⟨n,cn⟩ := cov
  have exists_sum (j : Nat) : ∃ z, PartialSum (Links K) e f
      (fun x w => Weight K e f x k w) S j z ∧ Radial (Links K) e z := by
    induction j with
    | zero =>
      rcases test o (zero_axis p.origin) with yes|no
      · exact ⟨e,⟨o,p.origin,.inl ⟨yes,reference law k⟩⟩,.inl rfl⟩
      exact ⟨o,⟨o,p.origin,.inr ⟨no,p.origin⟩⟩,zero_axis p.origin⟩
    | succ j ih =>
      obtain ⟨a,sa,ra⟩ := ih
      obtain ⟨x,hx,mx,_⟩ := index_value p (j+1)
      rcases test x mx.radial with yes|no
      · obtain ⟨w,rw,sw,_⟩ := weight law x k
        obtain ⟨b,add⟩ := op.sum_exists p.origin ra (norm_square_fixed p sw).1
        exact ⟨b,⟨x,hx,.inl ⟨yes,a,w,sa,rw,add⟩⟩,add.1⟩
      exact ⟨a,⟨x,hx,.inr ⟨no,sa⟩⟩,ra⟩
  obtain ⟨z,hz,_⟩ := exists_sum n
  refine ⟨z,⟨n,cn,hz⟩,fun a ha => mass_unique p anc ?_ ha ⟨n,cn,hz⟩⟩
  intro x a b ra rb
  obtain ⟨_,_,_,_,only⟩ := weight law x k
  exact (only _ ra).trans (only _ rb).symm

#print axioms PartialSum
#print axioms Covers
#print axioms Mass
#print axioms Layer
#print axioms numbered
#print axioms stage_cover
#print axioms pad
#print axioms partial_unique
#print axioms mass_unique
#print axioms mass_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History

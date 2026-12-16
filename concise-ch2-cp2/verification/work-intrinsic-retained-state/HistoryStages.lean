import HistoryBound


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

theorem retained (law : ReturnsAt K e f o) (n : Nat) : Growth.Stage K n o :=
  Growth.later (Nat.zero_le n) (show Growth.Stage K 0 o from (geometry law).1.origin)

theorem past (law : ReturnsAt K e f o) (num : Numeral (Links K) e f n m)
    (sx : Growth.Stage K j x) (new : ¬ Growth.Stage K n x) : NormLess (Links K) e m x := by
  obtain ⟨p,anc,_⟩ := geometry law
  induction j with
  | zero => exact (new (Growth.later (Nat.zero_le n) sx)).elim
  | succ j ih =>
    obtain ⟨_,_,top⟩ := stage_max law (j+1)
    rcases stage_test law j (top x sx).1.radial with old|fresh
    · exact ih old
    obtain ⟨a,ha,_⟩ := index_value p j
    have nj : n ≤ j := Nat.le_of_not_gt (fun h => new (Growth.later h sx))
    exact norm_strict_right p anc (index_le p anc num ha nj) (fresh_bound law ha sx fresh)

theorem empty_prefix (law : ReturnsAt K e f o) {l : Nat} (le : l ≤ n)
    (s : PartialSum (Links K) e f R
      (fun x => Growth.Stage K j x ∧ ¬ Growth.Stage K n x) l z) : Origin (Links K) z := by
  obtain ⟨p,anc,_⟩ := geometry law
  have no (u : Nat) (hu : u ≤ n) (x : X) (hx : Numeral (Links K) e f u x)
      (h : Growth.Stage K j x ∧ ¬ Growth.Stage K n x) : False := by
    obtain ⟨m,hm,_⟩ := index_value p n
    exact Nat.not_lt_of_ge hu ((index_order p anc hm hx).mp (past law hm h.1 h.2))
  induction l generalizing z with
  | zero =>
    obtain ⟨x,hx,a⟩ := s
    exact (a.resolve_left (fun h => no 0 le x hx h.1)).2
  | succ l ih =>
    obtain ⟨x,hx,a⟩ := s
    exact ih (Nat.le_of_succ_le le) (a.resolve_left (fun h => no (l+1) le x hx h.1)).2

/-- Every finite block of future additions fits below the same reciprocal.
    The cutoff j can be arbitrarily far beyond n. -/
theorem tail_bound (law : ReturnsAt K e f o)
    (allow : ∀ x w, R x w → ∃ d h, K x x d ∧ SquareValue (Links K) e f w ∧
      Times (Links K) e f w d h ∧ NormBelow (Links K) e f h e)
    (num : Numeral (Links K) e f (n+1) m) (inv : Times (Links K) e f m t e)
    (s : Mass (Links K) e f R (fun x => Growth.Stage K j x ∧ ¬ Growth.Stage K n x) z) :
    NormLess (Links K) e z t := by
  obtain ⟨p,anc,_⟩ := geometry law
  have op := Seed.moves p.incidence p.moves
  apply bound_from (n:=n) law allow _ s
  intro r x a sr hx ia
  obtain ⟨_,_,_,only⟩ := index_value p (n+1)
  obtain rfl := (only _ num).trans (only _ hx).symm
  have nz := (index_positive p anc num (Nat.succ_le_succ (Nat.zero_le n))).2
  have eq : a=t := PencilMoves.cancel_factor p.incidence.rays nz ia inv
  subst a
  have rt := (product_axes inv).2
  exact ⟨t,op.commute p.origin (op.plus_zero rt (empty_prefix law (Nat.le_refl n) sr)),norm_refl p rt⟩

theorem weight_budget (law : ReturnsAt K e f o) (hi : 1 ≤ i) (x w : X) (wt : Weight K e f x i w) :
    ∃ d h, K x x d ∧ SquareValue (Links K) e f w ∧
      Times (Links K) e f w d h ∧ NormBelow (Links K) e f h e :=
  budget law (Nat.le_refl 1) hi ((represented law).mpr wt)

theorem initial (law : ReturnsAt K e f o) (so : S o)
    (s : PartialSum (Links K) e f (fun x w => Weight K e f x i w) S 0 z) : z=e := by
  obtain ⟨x,hx,a⟩ := s
  have xo := (geometry law).1.pin hx
  subst x
  obtain ⟨_,_,_,_,only⟩ := weight law o i
  exact (only _ (a.resolve_right (fun h => h.1 so)).2).trans (only _ (reference law i)).symm

theorem total_bound (law : ReturnsAt K e f o) (hi : 1 ≤ i) (so : S o)
    (two : Plus (Links K) e f e e t)
    (s : Mass (Links K) e f (fun x w => Weight K e f x i w) S z) :
    NormBelow (Links K) e f e z ∧ NormLess (Links K) e z t := by
  obtain ⟨p,anc,_⟩ := geometry law
  have op := Seed.moves p.incidence p.moves
  constructor
  · obtain ⟨n,cov,sum⟩ := s
    clear cov
    induction n generalizing z with
    | zero =>
      have eq := initial law so sum
      subst z
      exact norm_refl p (.inl rfl)
    | succ n ih =>
      obtain ⟨x,_,h⟩ := sum
      rcases h with ⟨_,a,w,sa,rw,add⟩|⟨_,sz⟩
      · exact norm_trans p anc (ih sa) ⟨w,(Temperature.positive law rw).1,add⟩
      exact ih sz
  apply bound_from (n:=0) law (weight_budget law hi) _ s
  intro r x a sr hx ia
  have re := initial law so sr
  subst r
  obtain ⟨y,hy,yx⟩ := hx
  have xe := op.single p.origin yx (op.commute p.origin (op.plus_zero (.inl rfl) hy))
  subst x
  have ae := PencilMoves.cancel_factor p.incidence.rays p.unit ia (p.unit_left (.inl rfl))
  subst a
  exact ⟨t,two,norm_refl p two.1⟩

#print axioms retained
#print axioms past
#print axioms empty_prefix
#print axioms tail_bound
#print axioms weight_budget
#print axioms initial
#print axioms total_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History

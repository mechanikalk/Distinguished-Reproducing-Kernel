import RHIndexProduct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {e o f s t x y : X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {U F : ι → ι → X → Prop} {G : ι → ι → X → X → Prop} {i j : ι}
variable {u v : ι → X → Prop}

/-- Recover a summand before scaling at each index. This also covers
    zero multipliers, since the witnesses supply the preimages. -/
theorem index_unmul (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (rs : Aligned Q e s) (h : H v t)
    (step : ∀ i b, I i → v i b → ∃ a, u i a ∧ am_mul Q e o s a b) :
    ∃ a, H u a ∧ am_mul Q e o s a t := by
  refine sum (fun S L => (∀ i b, S i → v i b → ∃ a, u i a ∧ am_mul Q e o s a b) →
    ∀ t, L v t → ∃ a, L u a ∧ am_mul Q e o s a t) ?_ ?_ step t h
  · intro _ z hz
    cases hz
    exact ⟨o,rfl,am_zero_right w rs⟩
  rintro S L i ih _ all z ⟨b,d,hb,hd,bd⟩
  obtain ⟨a,ha,sa⟩ := ih (fun j r hj => all j r (.inl hj)) b hb
  obtain ⟨c,hc,sc⟩ := all i d (.inr rfl) hd
  obtain ⟨p,ac⟩ := (an_group w).reversible.toProbeSum.total a c
  obtain ⟨_,sp,_⟩ := am_total w rs p
  exact ⟨p,⟨a,c,ha,hc,ac⟩,am_move w sp am_refl am_refl
    ((an_group w).single (ag_distrib w ac sa sc sp) bd)⟩

/-- With one edge left, multiply the running product by the last entry. -/
def WalkEdge (Q : X → X → Prop) (e o : X) {ι : Type} (U : ι → ι → X → Prop)
    (i j : ι) (s t : X) :=
  ∃ a, U i j a ∧ am_mul Q e o s a t

/-- Choose the first intermediate vertex, multiply its edge into the
    running product, then continue inside the remaining sums. -/
def WalkNext (Q : X → X → Prop) (e o : X) {ι : Type} (H : (ι → X → Prop) → X → Prop)
    (U : ι → ι → X → Prop) (G : ι → ι → X → X → Prop) (i j : ι) (s t : X) :=
  H (fun k b => ∃ a r, U i k a ∧ am_mul Q e o s a r ∧ G k j r b) t

/-- One positive length indexes two calculations. F uses matrix
    multiplication. G sums path products with a supplied initial factor.
    No equality between the calculations is part of the recursion. -/
def IndexPower (Q : X → X → Prop) (e o : X) {ι : Type} (H : (ι → X → Prop) → X → Prop)
    (U F : ι → ι → X → Prop) (G : ι → ι → X → X → Prop) :=
  ∀ C : (ι → ι → X → Prop) → (ι → ι → X → X → Prop) → Prop,
    C U (WalkEdge Q e o U) →
    (∀ L W, C L W → C (IndexProduct Q e o H U L) (WalkNext Q e o H U W)) → C F G

theorem index_power_one : IndexPower Q e o H U U (WalkEdge Q e o U) :=
  fun _ start _ => start

theorem index_power_next (power : IndexPower Q e o H U F G) :
    IndexPower Q e o H U (IndexProduct Q e o H U F) (WalkNext Q e o H U G) :=
  fun C start next => next F G (power C start next)

theorem index_power_axis (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (axis : ∀ i j x, I i → I j → U i j x → Aligned Q e x)
    (power : IndexPower Q e o H U F G) (hi : I i) (hj : I j) (entry : F i j x) :
    Aligned Q e x :=
  power (fun L _ => ∀ i j x, I i → I j → L i j x → Aligned Q e x)
    axis (fun _ _ ih _ _ _ => index_product_axis w sum ih) i j x hi hj entry

theorem index_power_total (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (axis : ∀ i j x, I i → I j → U i j x → Aligned Q e x)
    (total : ∀ i j, I i → I j → ∃ x, U i j x)
    (power : IndexPower Q e o H U F G) (hi : I i) (hj : I j) : ∃ x, F i j x :=
  power (fun L _ => ∀ i j, I i → I j → ∃ x, L i j x)
    total (fun _ _ ih _ _ => index_product_total w sum axis total ih) i j hi hj

theorem index_power_single (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (single : ∀ i j x y, I i → I j → U i j x → U i j y → SameRow Q x y)
    (power : IndexPower Q e o H U F G) (hi : I i) (hj : I j)
    (one : F i j x) (two : F i j y) : SameRow Q x y :=
  power (fun L _ => ∀ i j x y, I i → I j → L i j x → L i j y → SameRow Q x y)
    single (fun _ _ ih _ _ _ _ => index_product_single w sum single ih) i j x y hi hj one two

/-- Distribute a factor through all the intermediate-vertex sums.
    The reverse direction reconstructs the aggregated matrix entry. -/
theorem index_walk_weight (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (axis : ∀ i j x, I i → I j → U i j x → Aligned Q e x)
    (power : IndexPower Q e o H U F G) (hi : I i) (hj : I j) (rs : Aligned Q e s) :
    G i j s t ↔ ∃ a, F i j a ∧ am_mul Q e o s a t := by
  refine power (fun L W => ∀ i j s t, I i → I j → Aligned Q e s →
    (W i j s t ↔ ∃ a, L i j a ∧ am_mul Q e o s a t)) ?_ ?_ i j s t hi hj rs
  · intro _ _ _ _ _ _ _
    exact Iff.rfl
  intro L W ih i j s t hi hj rs
  unfold WalkNext IndexProduct
  constructor
  · intro h
    refine index_unmul w sum rs h ?_
    rintro k b hk ⟨a,r,ha,sa,g⟩
    have ra := axis i k a hi hk ha
    obtain ⟨c,hc,rc⟩ := (ih k j r b hk hj (am_closed w sa ra)).mp g
    obtain ⟨d,ac,_⟩ := am_total w ra c
    obtain ⟨_,sd,_⟩ := am_total w rs d
    exact ⟨d,⟨a,c,ha,hc,ac⟩,am_move w sd am_refl am_refl (am_rev (am_assoc w sa ac rc sd))⟩
  rintro ⟨p,h,sp⟩
  refine index_mul w pin sum h sp ?_
  rintro k d b hk ⟨a,c,ha,hc,ac⟩ sd
  obtain ⟨r,sa,_⟩ := am_total w rs a
  exact ⟨a,r,ha,sa,(ih k j r b hk hj (am_closed w sa (axis i k a hi hk ha))).mpr
    ⟨c,hc,am_compose w sa ac sd⟩⟩

/-- Summing diagonal entries is precisely summing all closed walks.
    Repeated vertices and zero edge weights are included. -/
theorem index_walk_trace (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (axis : ∀ i j x, I i → I j → U i j x → Aligned Q e x)
    (power : IndexPower Q e o H U F G) :
    H (fun i => F i i) t ↔ H (fun i => G i i e) t := by
  constructor
  · intro h
    refine index_map sum h ?_
    intro i a hi ha
    exact (index_walk_weight w pin sum axis power hi hi am_unit).mpr ⟨a,ha,am_one_left⟩
  intro h
  refine index_map sum h ?_
  intro i a hi ha
  obtain ⟨b,hb,eb⟩ := (index_walk_weight w pin sum axis power hi hi am_unit).mp ha
  have eq : a = b := pin (rw_exact pin (index_power_axis w sum axis power hi hi hb))
    (am_congr w eb am_one_left am_refl am_refl)
  cases eq
  exact hb

#print axioms index_unmul
#print axioms WalkEdge
#print axioms WalkNext
#print axioms IndexPower
#print axioms index_power_one
#print axioms index_power_next
#print axioms index_power_axis
#print axioms index_power_total
#print axioms index_power_single
#print axioms index_walk_weight
#print axioms index_walk_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

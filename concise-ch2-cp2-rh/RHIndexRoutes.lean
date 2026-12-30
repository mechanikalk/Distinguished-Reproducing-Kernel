import RHIndexWalk

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {e o f s t x : X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {U F : ι → ι → X → Prop} {G : ι → ι → X → X → Prop} {i j α : ι}
variable {S : ι → (ι → ι → X → Prop) → X → Prop}
variable {K L : ((ι → ι → X → Prop) → X → Prop) → X → Prop}

/-- A route fold remembers the word of edges until the last vertex.
    S k is the prefix through the next label k. K reads the completed word. -/
def RouteFold (ι X : Type) :=
  ι → ι → (ι → (ι → ι → X → Prop) → X → Prop) →
    (((ι → ι → X → Prop) → X → Prop) → X → Prop) → X → Prop

variable {R : RouteFold ι X}

def RouteNext (Q : X → X → Prop) (e o : X) {ι : Type} (H : (ι → X → Prop) → X → Prop)
    (R : RouteFold ι X) (_i j : ι) (S : ι → (ι → ι → X → Prop) → X → Prop)
    (K : ((ι → ι → X → Prop) → X → Prop) → X → Prop) (t : X) :=
  H (fun k => R k j (fun l => SnocEdge Q e o (S k) k l) K) t

/-- Attach a route fold to a walk of the same positive length. At
    length one the last label j closes the supplied prefix immediately. -/
def WalkRoutes (Q : X → X → Prop) (e o : X) {ι : Type} (H : (ι → X → Prop) → X → Prop)
    (U : ι → ι → X → Prop) (G : ι → ι → X → X → Prop) (R : RouteFold ι X) :=
  ∀ C : (ι → ι → X → X → Prop) → RouteFold ι X → Prop,
    C (WalkEdge Q e o U) (fun _ j S K => K (S j)) →
    (∀ W T, C W T → C (WalkNext Q e o H U W) (RouteNext Q e o H T)) → C G R

theorem index_routes_one :
    WalkRoutes Q e o H U (WalkEdge Q e o U) (fun _ j S K => K (S j)) :=
  fun _ start _ => start

theorem index_routes_next (routes : WalkRoutes Q e o H U G R) :
    WalkRoutes Q e o H U (WalkNext Q e o H U G) (RouteNext Q e o H R) :=
  fun C start step => step G R (routes C start step)

theorem index_routes (power : IndexPower Q e o H U F G) :
    ∃ R, WalkRoutes Q e o H U G R := by
  refine power (fun _ W => ∃ T, WalkRoutes Q e o H U W T) ⟨_,index_routes_one⟩ ?_
  rintro _ _ ⟨T,h⟩
  exact ⟨_,index_routes_next h⟩

/-- Replacing the reading of each completed word transports the sum.
    Every word seen by the replacement has the stated endpoints. -/
theorem index_route_map (sum : IndexSum Q o I H) (routes : WalkRoutes Q e o H U G R)
    (paths : ∀ k, EdgeWord Q e o α k (S k))
    (step : ∀ W x, EdgeWord Q e o α j W → K W x → L W x)
    (h : R i j S K t) : R i j S L t := by
  refine routes (fun _ T => ∀ i (S : ι → (ι → ι → X → Prop) → X → Prop) t,
    (∀ k, EdgeWord Q e o α k (S k)) →
    T i j S K t → T i j S L t) ?_ ?_ i S t paths h
  · intro _ S t paths val
    exact step (S j) t (paths j) val
  intro W T ih i S t paths val
  unfold RouteNext at val ⊢
  refine index_map sum val ?_
  intro k b _ hb
  exact ih k (fun l => SnocEdge Q e o (S k) k l) b (fun _ => word_snoc (paths k)) hb

/-- A sum contains an actual entry at every included label. -/
theorem index_at (sum : IndexSum Q o I H) {u : ι → X → Prop} (hi : I i) (h : H u t) :
    ∃ a, u i a := by
  refine sum (fun J B => J i → ∀ x, B u x → ∃ a, u i a) (fun h => h.elim) ?_ hi t h
  rintro J B j ih _ mem x ⟨a,b,ha,hb,_⟩
  rcases mem with old|rfl
  · exact ih old a ha
  exact ⟨b,hb⟩

/-- A nonempty fold of products supplies a prefix witness. This avoids
    assuming the raw table has entries away from the chosen routes. -/
theorem index_route_used (sum : IndexSum Q o I H) (routes : WalkRoutes Q e o H U G R)
    (hi : I i) (h : R i j S (fun W => W U) t) : ∃ k a, S k U a := by
  refine routes (fun _ T => ∀ S t, T i j S (fun W => W U) t → ∃ k a, S k U a) ?_ ?_ S t h
  · exact fun _ b hb => ⟨j,b,hb⟩
  intro W T ih S t val
  unfold RouteNext at val
  obtain ⟨b,hb⟩ := index_at sum hi val
  obtain ⟨_,_,a,_,ha,_⟩ := ih (fun l => SnocEdge Q e o (S i) i l) b hb
  exact ⟨i,a,ha⟩

/-- Keeping the prefix as a word until the last edge gives the same
    result as carrying its scalar value through every intermediate sum. -/
theorem index_route_weight (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (single : ∀ i j a b, U i j a → U i j b → SameRow Q a b)
    (routes : WalkRoutes Q e o H U G R) (hj : I j)
    (start : ∀ k b, I k → (S k U b ↔ ∃ a, U i k a ∧ am_mul Q e o s a b)) :
    R i j S (fun W => W U) t ↔ G i j s t := by
  refine (routes (fun W T => WalkRoutes Q e o H U W T ∧
    ∀ i (S : ι → (ι → ι → X → Prop) → X → Prop) s t,
    (∀ k b, I k → (S k U b ↔ ∃ a, U i k a ∧ am_mul Q e o s a b)) →
    (T i j S (fun V => V U) t ↔ W i j s t)) ?_ ?_).2 i S s t start
  · exact ⟨index_routes_one,fun _ _ _ t h => h j t hj⟩
  intro W T prev
  refine ⟨index_routes_next prev.1,?_⟩
  intro i S s t first
  have tail {k : ι} {a r b : X} (hk : I k) (ha : U i k a) (sa : am_mul Q e o s a r) :
      T k j (fun l => SnocEdge Q e o (S k) k l) (fun V => V U) b ↔ W k j r b := by
    refine prev.2 k (fun l => SnocEdge Q e o (S k) k l) r b ?_
    intro l z _
    constructor
    · rintro ⟨p,c,hp,hc,pc⟩
      obtain ⟨d,hd,sd⟩ := (first k p hk).mp hp
      exact ⟨c,hc,am_move w pc (am_congr w sd sa am_refl (single i k d a hd ha)) am_refl am_refl⟩
    rintro ⟨c,hc,rc⟩
    exact ⟨r,c,(first k r hk).mpr ⟨a,ha,sa⟩,hc,rc⟩
  unfold RouteNext WalkNext
  constructor
  · intro h
    refine index_map sum h ?_
    intro k b hk hb
    obtain ⟨_,_,r,_,hr,_⟩ := index_route_used sum prev.1 hk hb
    obtain ⟨a,ha,sa⟩ := (first k r hk).mp hr
    exact ⟨a,r,ha,sa,(tail hk ha sa).mp hb⟩
  intro h
  refine index_map sum h ?_
  rintro k b hk ⟨a,r,ha,sa,g⟩
  exact (tail hk ha sa).mpr g

/-- Every closed walk in the trace may be read as an edge word. -/
theorem index_route_trace (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (axis : ∀ i j a, U i j a → Aligned Q e a)
    (single : ∀ i j a b, U i j a → U i j b → SameRow Q a b)
    (power : IndexPower Q e o H U F G) (routes : WalkRoutes Q e o H U G R) :
    H (fun i => F i i) t ↔ H (fun i => R i i (fun j V => V i j) (fun W => W U)) t := by
  have eq (i : ι) (a : X) (hi : I i) :
      R i i (fun j V => V i j) (fun W => W U) a ↔ G i i e a := by
    refine index_route_weight w sum single routes hi ?_
    intro k b _
    constructor
    · exact fun h => ⟨b,h,am_one_left⟩
    rintro ⟨c,hc,ec⟩
    have bc : b = c := pin (rw_exact pin (axis i k c hc)) (am_congr w ec am_one_left am_refl am_refl)
    cases bc
    exact hc
  refine (index_walk_trace w pin sum (fun i j a _ _ => axis i j a) power).trans ?_
  exact ⟨fun h => index_map sum h (fun i a hi => (eq i a hi).mpr),
    fun h => index_map sum h (fun i a hi => (eq i a hi).mp)⟩

theorem index_normalized_word (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (axis : ∀ i j a, U i j a → Aligned Q e a)
    (single : ∀ i j a b, U i j a → U i j b → SameRow Q a b)
    (pos : ∀ i, ∃ d, U i i d ∧ ro_positive Q e o d)
    {W : (ι → ι → X → Prop) → X → Prop} (path : EdgeWord Q e o i i W) :
    W (Amplitude Q e o U) x ↔
      ∃ n d, W U n ∧ W (fun i _ => U i i) d ∧ ro_positive Q e o d ∧ am_mul Q e o x d n := by
  constructor
  · intro h
    obtain ⟨n,raw,_⟩ := word_lift (U:=Amplitude Q e o U) (V:=U) w path (by
      rintro i j _ ⟨_,_,_,a,_,_,_,ha,_⟩
      exact ⟨a,ha,axis i j a ha⟩) h
    obtain ⟨d,diag,pd⟩ := word_map (U:=U) (V:=fun i _ => U i i) path
      (fun _ _ _ t => ro_positive Q e o t) (fun i _ _ _ => pos i) (by
        intro _ _ _ _ _ _ t _ pr pt _
        obtain ⟨s,rt,_⟩ := am_total w (am_star_axis w (ro_self w pr.1)) t
        exact ⟨s,rt,ro_times w pr pt rt⟩) raw
    exact ⟨n,d,raw,diag,pd,(normalized_word w pin path axis single pos raw diag).mp h⟩
  rintro ⟨n,d,raw,diag,_,xd⟩
  exact (normalized_word w pin path axis single pos raw diag).mpr xd

/-- On a positive diagonal the normalized trace sums the raw products
    divided by the visited diagonal products, with one factor per visit.
    The numerator may vanish. -/
theorem index_normalized_trace (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (axis : ∀ i j a, U i j a → Aligned Q e a)
    (single : ∀ i j a b, U i j a → U i j b → SameRow Q a b)
    (pos : ∀ i, ∃ d, U i i d ∧ ro_positive Q e o d)
    (power : IndexPower Q e o H (Amplitude Q e o U) F G)
    (routes : WalkRoutes Q e o H (Amplitude Q e o U) G R) :
    H (fun i => F i i) t ↔ H (fun i => R i i (fun j V => V i j)
      (fun W z => ∃ n d, W U n ∧ W (fun i _ => U i i) d ∧ ro_positive Q e o d ∧
        am_mul Q e o z d n)) t := by
  have ax : ∀ i j a, Amplitude Q e o U i j a → Aligned Q e a := by
    rintro _ _ _ ⟨_,_,_,_,_,_,_,_,p⟩
    exact ad_axis w p
  have uniq : ∀ i j a b, Amplitude Q e o U i j a → Amplitude Q e o U i j b → SameRow Q a b := by
    rintro i j a b ⟨p,q,d,c,hp,hq,pq,hc,ad⟩ g
    obtain ⟨v,bd,hv⟩ := amplitude_product w single g hp hq pq
    have rd := am_closed w pq (diagonal_live w hq).1
    have nd := aq_live w pq (diagonal_live w hp).2 (diagonal_live w hq).2
    exact (am_cancel w nd (aq_comm w ad rd) (aq_comm w bd rd)).mpr (single i j c v hc hv)
  refine (index_route_trace w pin sum ax uniq power routes).trans ?_
  constructor
  · intro h
    refine index_map sum h ?_
    intro i z _ hz
    refine index_route_map (α:=i) sum routes ?_ ?_ hz
    · exact fun _ => word_edge
    intro W x path
    exact (index_normalized_word w pin axis single pos path).mp
  intro h
  refine index_map sum h ?_
  intro i z _ hz
  refine index_route_map (α:=i) sum routes ?_ ?_ hz
  · exact fun _ => word_edge
  intro W x path
  exact (index_normalized_word w pin axis single pos path).mpr

#print axioms RouteFold
#print axioms RouteNext
#print axioms WalkRoutes
#print axioms index_routes_one
#print axioms index_routes_next
#print axioms index_routes
#print axioms index_route_map
#print axioms index_at
#print axioms index_route_used
#print axioms index_route_weight
#print axioms index_route_trace
#print axioms index_normalized_word
#print axioms index_normalized_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

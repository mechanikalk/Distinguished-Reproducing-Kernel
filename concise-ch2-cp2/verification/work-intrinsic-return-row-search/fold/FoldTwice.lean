import FoldCenter

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- A repeated composite and the composite of the repetitions
    have the same endpoint. Evaluate at the two distinguished names.
    Identity comparisons first force unique names on their line. -/
theorem hs_twice_pin (zero : Origin Q o)
    (root : ∀ a, Aligned Q e a → Origin Q a ∨ ∃ H J u, pmv_pair Q H J ∧ H e u ∧ H u a)
    (law : ∀ H J A B, pmv_pair Q H J → pmv_pair Q A B → ∀ x y z, (x=e ∨ x=o) →
      Chain (Chain H A) (Chain H A) x y → Chain (Chain H H) (Chain A A) x z → y=z) :
    DistinctAxis Q e := by
  have twins : pmv_pair Q (SameRow Q) Eq := by
    refine ⟨⟨fun x => ⟨x,am_refl⟩,fun x => ⟨x,am_refl⟩,?_⟩,(hs_exact_id Q).2.1,?_⟩
    · intro x y xy k
      constructor
      · rintro ⟨u,r,h⟩
        exact ⟨u,r,am_trans h xy⟩
      rintro ⟨u,r,h⟩
      exact ⟨u,r,am_trans h (am_rev xy)⟩
    intro x y a b xa yb hit
    subst b
    exact (xa y).mp hit
  have unique {H J : X → X → Prop} (h : pmv_pair Q H J)
      {a b c : X} (start : a=e ∨ a=o) (l : Chain H H a b) (r : Chain H H a c) :
      b=c := by
    obtain ⟨u,au,ub⟩ := l
    exact law H J Eq Eq h (hs_exact_id Q) a b c start
      ⟨u,⟨u,au,rfl⟩,b,ub,rfl⟩ ⟨c,r,c,rfl,rfl⟩
  intro x y rx yx
  rcases root x (rw_align rx) with blank|⟨H,J,u,h,eu,ux⟩
  · have ox := hs_shift_blank zero blank
    exact unique twins (.inr rfl) ⟨x,ox,am_rev yx⟩ ⟨x,ox,am_refl⟩
  exact unique (pmv_join h twins) (.inl rfl)
    ⟨u,⟨u,eu,am_refl⟩,x,ux,am_rev yx⟩ ⟨u,⟨u,eu,am_refl⟩,x,ux,am_refl⟩

/-- Recover commutation by comparing H A H A and H H A A at e.
    Faithfulness propagates the equality to all rows. Cancel the
    common first and last movements before comparing the names. -/
theorem hs_twice_order (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (root : ∀ a, Aligned Q e a → Origin Q a ∨ ∃ H J u, pmv_pair Q H J ∧ H e u ∧ H u a)
    (miss : ¬ Aligned Q i j)
    (law : ∀ H J A B, pmv_pair Q H J → pmv_pair Q A B → ∀ x y z, (x=e ∨ x=o) →
      Chain (Chain H A) (Chain H A) x y → Chain (Chain H H) (Chain A A) x z → y=z) :
    ∀ H J A B, pmv_pair Q H J → pmv_pair Q A B → ∀ x u y v z, (x=e ∨ x=o) →
      H x u → A u y → A x v → H v z → z=y := by
  have pin : DistinctAxis Q e := fun rx yx => hs_twice_pin zero root law rx yx
  have axes {a : X} (ea : Aligned Q e a) :
      SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a := by
    rcases root a ea with blank|⟨_,_,u,h,eu,ua⟩
    · exact .inl (hs_shift_blank zero blank)
    exact .inr ⟨_,_,pmv_join h h,u,eu,ua⟩
  have off : ¬ ∀ z, Aligned Q e z := by
    intro all
    rcases axes (all i) with row|⟨_,_,h,ei⟩
    · exact miss (hs_col_blank (fun t q => zero t ((row t).mpr q)) j)
    exact miss (total_aligned_flip ((h.1.2.2 ei j).mp (total_aligned_flip (all j))))
  intro H J A B h m x u y v z start xu uy xv vz
  have p := rw_motion_reflect sym axes off h
  have q := rw_motion_reflect sym axes off m
  have pair := sc_join p q
  have left := sc_join pair pair
  have right := sc_join (sc_join p p) (sc_join q q)
  obtain ⟨b,eb⟩ := left.1.1 e
  obtain ⟨c,ec⟩ := right.1.1 e
  have bc := law _ _ _ _ h m e b c (.inl rfl) eb ec
  subst c
  have faithful := hs_pair_faithful sym axes off left right eb ec
  obtain ⟨t,tx⟩ := p.1.2.1 x
  obtain ⟨a,za⟩ := q.1.1 z
  obtain ⟨d,yd⟩ := q.1.1 y
  have ad : SameRow Q a d := faithful.1 ⟨v,⟨x,tx,xv⟩,z,vz,za⟩ ⟨u,⟨x,tx,xu⟩,y,uy,yd⟩
  have ey : Aligned Q e y := by
    rcases start with rfl|rfl
    · exact pair.1.aligned ⟨u,xu,uy⟩
    exact hs_axis_zero ((sc_origin pair ⟨u,xu,uy⟩).mp zero) e
  exact pin (rw_exact pin ey) (rw_pair_congr (rb_shift_back q) za yd ad)

/-- The converse uses the common mixed placement, without choosing a
    field or an arithmetic operation. -/
theorem hs_twice_forward (full : hs_exact_exchange Q e o) :
    ∀ H J A B, pmv_pair Q H J → pmv_pair Q A B → ∀ x y z, (x=e ∨ x=o) →
      Chain (Chain H A) (Chain H A) x y → Chain (Chain H H) (Chain A A) x z → y=z := by
  obtain ⟨sym,zero,_,⟨w,miss⟩,_,root,swap,_⟩ := hs_exact_exchange_parts.mp full
  obtain ⟨pin,joint⟩ := hs_exact_exchange_joint zero root swap
  have off : ¬ ∀ z, Aligned Q e z := fun all => miss (all w)
  have order : hs_pair_order Q := fun h m xa ab xc cd =>
    hs_rectangle_order sym zero off (hs_exact_exchange_forward full).2 joint h m xa ab xc cd
  have test := hs_rectangle_single joint
  rintro H J A B h m x y z start ⟨v,⟨a,xa,av⟩,t,vt,ty⟩ ⟨u,⟨b,xb,bu⟩,r,ur,rz⟩
  have p := hs_orbit_reflect sym zero off test h
  have q := hs_orbit_reflect sym zero off test m
  obtain ⟨c,ac⟩ := p.1.1 a
  obtain ⟨d,cd⟩ := q.1.1 c
  have cu := rw_pair_congr p ac bu (rw_pair_congr p xa xb am_refl)
  have tr := am_trans (order q p av vt ac cd) (rw_pair_congr q cd ur cu)
  have eq := rw_pair_congr q ty rz tr
  have both := sc_join (sc_join p p) (sc_join q q)
  have xz : Chain (Chain H H) (Chain A A) x z := ⟨u,⟨b,xb,bu⟩,r,ur,rz⟩
  have ez : Aligned Q e z := by
    rcases start with rfl|rfl
    · exact both.1.aligned xz
    exact hs_axis_zero ((sc_origin both xz).mp zero) e
  exact pin (rw_exact pin ez) eq

/-- No supplied off-line point, aligned contact at the reference,
    prescribed center motion or comparison of the two orders occurs
    among the tests. One contact crosses rays under a symmetry of triples. -/
theorem hs_twice_criterion :
    hs_exact_exchange Q e o ↔
      (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧
      (∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧
      (∀ a, Aligned Q e a → Origin Q a ∨ ∃ H J u, pmv_pair Q H J ∧ H e u ∧ H u a) ∧
      (∀ H J A B, pmv_pair Q H J → pmv_pair Q A B → ∀ x y z, (x=e ∨ x=o) →
      Chain (Chain H A) (Chain H A) x y → Chain (Chain H H) (Chain A A) x z → y=z) ∧
      ∃ G x y u v, hs_col_action Q G ∧ G x u ∧ G y v ∧
        Q x y ∧ Q u v ∧ Aligned Q x y ∧ ¬ Aligned Q u v := by
  constructor
  · intro full
    obtain ⟨sym,zero,hit,⟨b,away⟩,turn,root,swap,_,g,oe⟩ :=
      hs_exact_exchange_parts.mp full
    have test := hs_rectangle_single (hs_exact_exchange_joint zero root swap).2
    have s : hs_focus Q e o :=
      ⟨sym,zero,fun al => hs_orbit_axes zero test al,turn,_,e,b,g,oe,away⟩
    exact ⟨sym,zero,turn,root,hs_twice_forward full,hs_recenter_event s hit⟩
  rintro ⟨sym,zero,turn,root,law,_,x,y,_,_,g,xu,yv,xy,_,al,off⟩
  have swap := hs_twice_order sym zero root off law
  have joint := (hs_exact_exchange_joint zero root swap).2
  obtain ⟨s,move⟩ := hs_recenter_move sym zero turn joint g xu yv al off
  exact hs_exact_exchange_parts.mpr ⟨sym,zero,⟨x,y,al,xy⟩,
    hs_focus_outside s (hs_focus_live s),turn,root,swap,move⟩

#print axioms hs_twice_pin
#print axioms hs_twice_order
#print axioms hs_twice_forward
#print axioms hs_twice_criterion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

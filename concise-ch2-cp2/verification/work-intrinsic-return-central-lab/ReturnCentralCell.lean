import ReturnCentralImages

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Return on the normalized relation can be checked at one
asymmetric entry. The forward and backward readings suffice. -/
theorem zcn_cycle (g : uc_base Q e o M) (asym : ¬ ent_same Q x y y x) :
    uc_process Q e o M ↔
    ∀ A B, sc_pair Q A B → ∀ u v w z, A x u → A y v → B w x → B z y → ent_same Q u v w z := by
  obtain ⟨Y,R,F,E,I,O,d,sep,distinct,de,dz,p,anc⟩ := uc_plane g
  obtain ⟨x',dx⟩ := d.left x
  obtain ⟨y',dy⟩ := d.left y
  obtain ⟨t,_,pair,_⟩ := pair_value p x' y'
  obtain ⟨s,_,rev,_⟩ := pair_value p y' x'
  have first := zcn_test g d de dz sep distinct p anc dx dy pair
  constructor
  · intro ok
    have comm : Abelian R E I := fun {_ _ _} h =>
      (uc_chart_iff g d de dz sep p anc).mp (uc_edges.mp ok).2 h
    apply first.mpr
    intro a b r s h ab at' bt rb
    obtain ⟨_,prod⟩ := p.product ab.radial ab.1
    exact p.associate (comm bt) (comm prod) (commute_reassociate p (comm at') prod rb)
  intro test
  have base := (cpx_marked.mpr (oc_backward (cf_plain g))).1
  have second := zcn_test g d de dz sep distinct p anc dy dx rev
  have ne : t ≠ s := fun eq => asym
    ((zcn_value g d de sep distinct p dx dy dy dx pair).mpr (eq.symm ▸ rev))
  refine uc_edges.mpr ⟨g,(uc_skew_iff g d de dz sep p anc).mpr ?_⟩
  intro a b u v ab az uv uz
  exact zcn_skew p (pair_hermitian p pair rev) ne (first.mp test)
    (second.mp fun A B m _ _ _ _ yv xu zy wx => ent_flip base (test A B m _ _ _ _ xu yv wx zy))
    ab az uv uz

/-- A single asymmetric cell suffices. For a paired motion compare
the two forward images of the labels with their two backward images
under its partner. Both readings may change from the original. -/
theorem zcn_cell (fr : ent_frame Q e o M) (asym : ¬ ent_same Q x y y x) :
    ent_datum Q ↔
    ∀ A B, pmv_pair Q A B → ∀ u v w z, A x u → A y v → B w x → B z y → ent_same Q u v w z := by
  obtain ⟨h,r⟩ := ent_marked.mp fr
  obtain ⟨D,N,_,s,g⟩ := ent_origin fr
  have ne : ¬ ent_same (ProbeHit Q D) x y y x := fun k => asym ((ent_twist h s g).mp k)
  apply ((zcn_transfer h r s g).trans (zcn_cycle g ne)).trans
  constructor
  · intro test A B m u v w z xu yv wx zy
    have t := (phl_pair h.1 s g).mp ((cpx_pairs h).1 _ _ m)
    exact (ent_twist h s g).mp (test _ _ t _ _ _ _ xu yv wx zy)
  intro test A B p u v w z xu yv wx zy
  exact (ent_twist h s g).mpr (test A B (pmv_of ((phl_pair h.1 s g).mpr p))
    _ _ _ _ xu yv wx zy)

/-- The frame supplies the asymmetric cell. This test is equivalent
to the return datum on the full table. -/
theorem zcn_return : ent_datum Q ↔
    ∃ e o M t, ent_frame Q e o M ∧ ¬ ent_same Q e t t e ∧
      ∀ A B, pmv_pair Q A B → ∀ u v w z,
        A e u → A t v → B w e → B z t → ent_same Q u v w z := by
  constructor
  · rintro ⟨e,o,M,fr,keep⟩
    obtain ⟨t,ne⟩ := fr.2.2.2.1
    exact ⟨e,o,M,t,fr,ne,(zcn_cell fr ne).mp ⟨e,o,M,fr,keep⟩⟩
  rintro ⟨e,o,M,t,fr,ne,test⟩
  exact (zcn_cell fr ne).mpr test

/-- One direction of each probe implication suffices. Reversing
the paired motion exchanges its two tested readings. -/
theorem zcn_positive (fr : ent_frame Q e o M) (asym : ¬ ent_same Q x y y x) :
    ent_datum Q ↔
    ∀ A B, pmv_pair Q A B → ∀ u v w z, A x u → A y v → B w x → B z y →
      ∀ H J, pmv_pair Q H J → Chain H Q u v → Chain H Q w z := by
  apply (zcn_cell fr asym).trans
  constructor
  · intro test A B m u v w z xu yv wx zy H J n
    exact (test A B m u v w z xu yv wx zy H J n).mp
  intro test A B m u v w z xu yv wx zy H J n
  have base := (ent_marked.mp fr).1
  have back := pmv_of (rb_shift_back (sc_swap base.1 ((cpx_pairs base).1 A B m)))
  exact ⟨test A B m u v w z xu yv wx zy H J n,
    test _ _ back w z u v wx zy xu yv H J n⟩

/-- Return of the one tested cell forces exact return of all cells. -/
theorem zcn_full (fr : ent_frame Q e o M) (asym : ¬ ent_same Q x y y x)
    (test : ∀ A B, pmv_pair Q A B → ∀ u v w z, A x u → A y v → B w x → B z y →
      ∀ H J, pmv_pair Q H J → Chain H Q u v → Chain H Q w z)
    (m : pmv_pair Q A B) (au : A a u) (bv : B b v) : ent_same Q a b u v :=
  ent_all ((zcn_positive fr asym).mpr test) m au bv
#print axioms zcn_cycle
#print axioms zcn_cell
#print axioms zcn_return
#print axioms zcn_positive
#print axioms zcn_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint


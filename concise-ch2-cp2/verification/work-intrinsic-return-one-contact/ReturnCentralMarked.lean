import ReturnCentralNormal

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

/-- The pre-cycle chart only needs the unordered readings of one
asymmetric cell under simultaneous motions and equal lengths at
the mark for each forward and backward pair. -/
theorem zcn_marked (g : uc_base Q e o M) (asym : ¬ ent_same Q x y y x) :
    uc_process Q e o M ↔
      (∀ A, sc_pair Q A A → ∀ u v, A x u → A y v →
        ent_same Q x y u v ∨ ent_same Q y x u v) ∧
      ∀ A B, sc_pair Q A B → ∀ u v, A e u → B v e → ent_same Q u u v v := by
  obtain ⟨Y,R,F,E,I,O,d,sep,distinct,de,dz,p,anc⟩ := uc_plane g
  obtain ⟨x',dx⟩ := d.left x
  obtain ⟨y',dy⟩ := d.left y
  obtain ⟨t,_,pair,_⟩ := pair_value p x' y'
  obtain ⟨s,_,rev,_⟩ := pair_value p y' x'
  have norm := zcn_normal g d de dz sep distinct p anc
  have chart := uc_chart_iff g d de dz sep p anc
  constructor
  · intro ok
    have ab : Abelian R E I := fun {_ _ _} k => chart.mp (uc_edges.mp ok).2 k
    have keep := (zcn_one g d de dz sep distinct p anc dx dy pair).mpr (fun h => ab h)
    exact ⟨fun A n u v xu yv => .inl (keep A A n u v xu yv),norm.mpr (fun _ h => ab h)⟩
  rintro ⟨keep,sym⟩
  have ne : t ≠ s := fun eq => asym
    ((zcn_value g d de sep distinct p dx dy dy dx pair).mpr (eq.symm ▸ rev))
  have m : NormsCentral R E I := mixed_norms p (zcn_mixed p (norm.mp sym))
  have c : ScalarCentre R E I t := fun h =>
    zcn_unordered g d de dz sep distinct p anc dx dy pair rev m keep h
  refine uc_edges.mpr ⟨g,chart.mpr ?_⟩
  exact fun {_ _ _} h => centre_abelian p m (pair_hermitian p pair rev) ne c h

/-- Transfer the cycle from the original frame to its normalized table. -/
theorem zcn_transfer (h : cpx_base Q e o M) (r : rg_recur Q M)
    (s : sc_pair Q D D) (g : uc_base (ProbeHit Q D) e o N) :
    ent_datum Q ↔ uc_process (ProbeHit Q D) e o N := by
  have frame := cpx_marked.mp ⟨h,r⟩
  constructor
  · intro ok
    have prod := (rdr_products frame).mp (pmx_exact.mp (ent_iff.mp ok)).1
    exact (uc_before h.1 s g).mp ((oc_products frame).mp prod)
  intro result
  have tested := (uc_before h.1 s g).mpr result
  exact ent_iff.mpr (pmx_exact.mpr ⟨(rdr_products frame).mpr ((oc_products frame).mpr tested),
    e,o,M,cpx_read h,r⟩)

/-- Test only the marked point and one asymmetric entry. The two
orders of that entry need not be distinguished by the return test. -/
theorem zcn_minimal (fr : ent_frame Q e o M) (asym : ¬ ent_same Q x y y x) :
    ent_datum Q ↔
      (∀ A, pmv_pair Q A A → ∀ u v, A x u → A y v →
        ent_same Q x y u v ∨ ent_same Q y x u v) ∧
      ∀ A B, pmv_pair Q A B → ∀ u v, A e u → B v e → ent_same Q u u v v := by
  obtain ⟨h,r⟩ := ent_marked.mp fr
  obtain ⟨D,N,_,s,g⟩ := ent_origin fr
  have ne : ¬ ent_same (ProbeHit Q D) x y y x := fun k => asym ((ent_twist h s g).mp k)
  have test := (zcn_transfer h r s g).trans (zcn_marked g ne)
  constructor
  · intro ok
    refine ⟨fun _ m _ _ a b => .inl (ent_all ok m a b),?_⟩
    intro A B m u v eu ve
    have t := (phl_pair h.1 s g).mp ((cpx_pairs h).1 _ _ m)
    exact (ent_twist h s g).mp ((test.mp ok).2 _ _ t _ _ eu ve)
  rintro ⟨keep,sym⟩
  apply test.mpr
  constructor
  · intro A p u v xu yv
    exact (keep A (pmv_of ((phl_pair h.1 s g).mpr p)) u v xu yv).imp
      (ent_twist h s g).mpr (ent_twist h s g).mpr
  intro A B p u v eu ve
  exact (ent_twist h s g).mpr (sym A B (pmv_of ((phl_pair h.1 s g).mpr p)) u v eu ve)

/-- A fixed two-label test in the original relation. The frame
itself supplies the second label. -/
theorem zcn_two : ent_datum Q ↔
    ∃ e o M t, ent_frame Q e o M ∧ ¬ ent_same Q e t t e ∧
      (∀ A, pmv_pair Q A A → ∀ u v, A e u → A t v →
        ent_same Q e t u v ∨ ent_same Q t e u v) ∧
      ∀ A B, pmv_pair Q A B → ∀ u v, A e u → B v e → ent_same Q u u v v := by
  constructor
  · rintro ⟨e,o,M,fr,keep⟩
    obtain ⟨t,ne⟩ := fr.2.2.2.1
    exact ⟨e,o,M,t,fr,ne,(zcn_minimal fr ne).mp ⟨e,o,M,fr,keep⟩⟩
  rintro ⟨e,o,M,t,fr,ne,test⟩
  exact (zcn_minimal fr ne).mpr test

/-- Under the single asymmetric return, only equal diagonal
readings at the two images of the mark remain to test. -/
theorem zcn_residual (fr : ent_frame Q e o M) (asym : ¬ ent_same Q x y y x)
    (keep : ∀ A B, pmv_pair Q A B → ∀ u v, A x u → B y v → ent_same Q x y u v) :
    ent_datum Q ↔
      ∀ A B, pmv_pair Q A B → ∀ u v, A e u → B v e → ent_same Q u u v v :=
  ⟨fun ok => ((zcn_minimal fr asym).mp ok).2,
    fun sym => (zcn_minimal fr asym).mpr
      ⟨fun A p u v xu yv => .inl (keep A A p u v xu yv),sym⟩⟩
#print axioms zcn_marked
#print axioms zcn_transfer
#print axioms zcn_minimal
#print axioms zcn_two
#print axioms zcn_residual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint


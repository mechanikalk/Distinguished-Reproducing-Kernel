import SymmetryCoreRun


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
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

variable {S : X → Prop} {W : (X → X → Prop) → X → X → Prop}

/-- A square under composition, with the factor built from
    incidence motions commuting with the original motion. -/
def sc_factor (Q M T : X → X → Prop) :=
  ∃ H J, sc_pair Q H J ∧ (∀ x y, Chain H M x y ↔ Chain M H x y) ∧
    ∀ x y, T x y ↔ Chain H H x y

theorem sc_extend {T : X → X → Prop} (m : sc_pair Q M N) (sq : sc_factor Q M T) :
    sc_factor Q M (Chain (Chain T M) M) := by
  obtain ⟨H,J,h,move,rule⟩ := sq
  refine ⟨_,_,sc_join h m,?_,?_⟩
  · intro x y
    constructor
    · rintro ⟨a,p,ay⟩
      obtain ⟨b,xb,ba⟩ := (move _ _).mp p
      exact ⟨b,xb,a,ba,ay⟩
    rintro ⟨b,xb,a,ba,ay⟩
    exact ⟨a,(move _ _).mpr ⟨b,xb,ba⟩,ay⟩
  intro x y
  constructor
  · rintro ⟨c,⟨b,xb,bc⟩,cy⟩
    obtain ⟨a,xa,ab⟩ := (rule _ _).mp xb
    obtain ⟨u,au,uc⟩ := (move _ _).mp ⟨b,ab,bc⟩
    exact ⟨u,⟨a,xa,au⟩,c,uc,cy⟩
  rintro ⟨u,⟨a,xa,au⟩,c,uc,cy⟩
  obtain ⟨b,ab,bc⟩ := (move _ _).mpr ⟨u,au,uc⟩
  exact ⟨c,⟨b,(rule _ _).mpr ⟨a,xa,ab⟩,bc⟩,cy⟩

/-- The angular test detects the parity of a common iteration.
    The odd case contains the transverse point. In the even
    case the same iteration factors into two equal motions. -/
theorem sc_halve (run : sc_run Q e S W) (ne : ¬ Origin Q e) (nf : ¬ Origin Q f)
    (ef : sx_quiet Q e f) (fe : sx_quiet Q f e) (off : ¬ S f) (m : sc_pair Q M N) :
    sc_factor Q M (W M) := by
  have h := run (fun A B =>
    (A f ∧ sc_factor Q M (Chain (B M) M)) ∨ (A e ∧ sc_factor Q M (B M)))
    (.inl ⟨ef,M,N,m,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩) (by
      rintro A B (⟨af,h⟩|⟨ae,h⟩)
      · exact .inr ⟨⟨f,nf,af,fe⟩,h⟩
      exact .inl ⟨⟨e,ne,ae,ef⟩,sc_extend m h⟩)
  exact (h.resolve_left (fun v => off v.1)).2

theorem sc_shorten (g : sc_base Q e o) (run : sc_run Q e S W) (atE : S e)
    (ret : ∀ x, S x → Aligned Q e x) (read : sc_read Q e o W) :
    ∀ M N, sc_pair Q M N → sc_factor Q M (W M) := by
  obtain ⟨sym,_,zero,sh,turn,_⟩ := g
  have ne := sc_live sym sh
  have s := sx_graph sym zero ne
  have ax := sc_run_axis sym s zero ne run read
  have step := sc_step sym zero sh (sc_position s turn) ax
  obtain ⟨f,nf,ef⟩ := sx_live ne ⟨_,sc_layer run,atE,ret⟩
  obtain ⟨fe,off⟩ := sx_reverse sym zero step ef nf
  exact fun _ _ => sc_halve run ne nf ef fe (fun sf => off (ret _ sf))

theorem sc_collapse (g : sc_base Q e o) (c : sc_cycle Q e o) :
    sx_return Q e ∧ sc_repeat Q e o := by
  obtain ⟨S,W,run,atE,ret,read⟩ := c
  refine ⟨⟨_,sc_layer run,atE,ret⟩,?_⟩
  intro a ra
  rcases read a ra with eq|⟨M,N,m,h⟩
  · exact .inl eq
  obtain ⟨H,J,j,_,sq⟩ := sc_shorten g run atE ret read M N m
  refine .inr ⟨H,J,j,?_⟩
  intro U V u b
  apply (h _ _ u b).trans
  constructor
  · rintro ⟨t,v,et,tv,row⟩
    obtain ⟨k,tk,kv⟩ := (sq _ _).mp tv
    exact ⟨t,k,v,et,tk,kv,row⟩
  rintro ⟨t,k,v,et,tk,kv,row⟩
  exact ⟨t,v,et,(sq _ _).mpr ⟨k,tk,kv⟩,row⟩

#print axioms sc_factor
#print axioms sc_extend
#print axioms sc_halve
#print axioms sc_shorten
#print axioms sc_collapse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

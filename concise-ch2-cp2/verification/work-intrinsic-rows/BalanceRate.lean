import BalanceChart

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionBalance
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w k : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)

open SectionArch

/-- The scale and the tolerance can both be arbitrary represented
    norms. The bound comes from the unique radial fixed state. -/
theorem choose_resolution (uniq : Range.Unique (Entries (compactPoint (F:=F))))
    (hc : Cone c) (ht : Cone t) (nt : t ≠ 𝟘) :
    ∃ n : Nat, Cone (t*(SectionArch.mark n + 𝟙) + -c) := by
  obtain ⟨a,norm⟩ := cone_prod hc (cone_inv ht (mulI nt))
  obtain ⟨n,b,top⟩ := mark_bound_norm uniq a
  rw [norm] at top
  refine ⟨n,?_⟩
  rw [←top,show t*(c*Fld.inv t + b*b† + 𝟙) + -c =
      c*(t*Fld.inv t) + -c + t*(b*b† + 𝟙) by fring,mulI nt,mul1,addN,zero_add]
  exact cone_prod ht (cone_join ⟨b,rfl⟩ cone_one)

theorem eventual_gap (uniq : Range.Unique (Entries (compactPoint (F:=F))))
    (hq : Cone q) (small : Cone (𝟙 + -q)) (hc : Cone c) (ht : Cone t) (nt : t ≠ 𝟘) :
    ∃ n : Nat, ∀ j, n ≤ j → Cone (t + -(c*((limitsAt q j).1 + -(limitsAt q j).2))) := by
  obtain ⟨n,scale⟩ := choose_resolution uniq hc ht nt
  let a := SectionArch.mark (F:=F) n + 𝟙
  let g := (limitsAt q n).1 + -(limitsAt q n).2
  have smallg : Cone (t + -(c*g)) := by
    rw [show t + -(c*g)=t*(𝟙 + -(a*g)) + (t*a + -c)*g by fring]
    exact cone_join (cone_prod ht (slope_rate hq small n)) (cone_prod scale (slope_order hq small n).1)
  refine ⟨n,?_⟩
  intro j le
  obtain ⟨lo,hi⟩ := slope_later hq small le
  apply cone_chain smallg
  rw [show c*g + -(c*((limitsAt q j).1 + -(limitsAt q j).2)) =
    c*(((limitsAt q n).1 + -(limitsAt q j).1) + ((limitsAt q j).2 + -(limitsAt q n).2))
    by unfold g; fring]
  exact cone_prod hc (cone_join hi lo)

#print axioms choose_resolution
#print axioms eventual_gap
end Concise.FieldModel.SectionBalance

import ReturnShiftDual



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


variable {L A B : X → X → X → Prop}


theorem sh_keep_iff (g : Equivalent Q M) :
    sh_keep Q x y a ↔ sh_keep M x y a := by
  have d : Bridge Q M Eq :=
    ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,by rintro _ _ _ _ rfl rfl; exact g _ _⟩
  exact ⟨fun h i j ai s => (g _ _).mp (h _ _ ((g _ _).mpr ai)
      (push_sum d.flip rfl rfl rfl s)),
    fun h i j ai s => (g _ _).mpr (h _ _ ((g _ _).mp ai) (push_sum d rfl rfl rfl s))⟩

theorem sh_unique_new (du : Partners K L e f o) (c : L x y t) (d : L x y z) : t=z := by
  obtain ⟨p,anc,ab,_⟩ := geometry (datum_returns_at du.1)
  obtain ⟨_,_,_,only⟩ := dual_value p anc ab false x y
  exact (only t ((sd_pair_dual du _ _ _).mp c)).trans (only z ((sd_pair_dual du _ _ _).mp d)).symm

theorem sh_forward_live (du : Partners K L e f o) (x y : X) :
    ¬ L x y o ↔
      (∃ a, sh_keep (Links K) x y a ∧ ¬ K a y o) ∧
      (∃ b, sh_keep (Links K) y x b ∧ ¬ K x b o) := by
  have r := datum_returns_at du.1
  have p := r.spine
  constructor
  · intro good
    obtain ⟨t,d⟩ := du.2.1 x y
    have live : t≠o := fun eq => good (eq ▸ d)
    obtain ⟨a,b,g,h,at',bt⟩ := sh_both r ((sd_pair_dual du _ _ _).mp d)
      (fun z => live (p.pin z))
    exact ⟨⟨a,sh_shift p g,fun c => live (datum_functional r.datum _ _ _ _ at' c)⟩,
      b,sh_shift p h,fun c => live (datum_functional r.datum _ _ _ _ bt c)⟩
  rintro ⟨⟨a,g,h⟩,_⟩ cell
  rcases ca_origin r x with eq|nx
  · subst x
    exact p.unit ((sh_unique_new du (((sh_const du).mpr ⟨rfl,rfl⟩) y) cell).symm ▸ p.origin)
  obtain ⟨t,k⟩ := Escape.table_value r a y
  have d := (sh_pre r x y t).mp (.inr ⟨a,(sh_force r nx).mp g,k⟩)
  exact h (sh_unique_new du ((sd_pair_dual du _ _ _).mpr d) cell ▸ k)

theorem sh_backward_live (du : Partners K L e f o) (x y : X) :
    ¬ K x y o ↔
      (∃ a, sh_keep (Links L) x y a ∧ ¬ L a y o) ∧
      (∃ b, sh_keep (Links L) y x b ∧ ¬ L x b o) := by
  have r := datum_returns_at du.1
  constructor
  · intro good
    obtain ⟨t,d⟩ := Escape.table_value r x y
    have live : t≠o := fun eq => good (eq ▸ d)
    obtain ⟨i,_,_,ti,_⟩ := sh_fork r live
    obtain ⟨v,vi⟩ := (negate_bridge r.spine).right i
    obtain ⟨a,b,g,h,at',bt⟩ := sh_old_both du d ((sh_col du vi t).mpr ti)
    exact ⟨⟨a,sh_back_of du g,fun c => live (sh_unique_new du at' c)⟩,
      b,sh_back_of du h,fun c => live (sh_unique_new du bt c)⟩
  rintro ⟨⟨a,g,h⟩,_⟩ cell
  rcases ca_origin r x with eq|nx
  · subst x
    exact r.spine.unit ((datum_functional r.datum _ _ _ _ (r.1.1 y) cell).symm ▸ r.spine.origin)
  exact h ((sh_cell du ((sh_back du nx).mp g)).mp cell)

#print axioms sh_keep_iff
#print axioms sh_unique_new
#print axioms sh_forward_live
#print axioms sh_backward_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

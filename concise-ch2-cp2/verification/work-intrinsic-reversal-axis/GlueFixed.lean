import GlueReuse

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionGlue
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w k : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)
open SectionBalance SectionLimit CycleForms PhaseGrowth
variable {X Y Z U V W : Pt F} {M N : Pt F → Pt F → Prop}

/-- Membership in some relation which keeps all the required old
    comparisons. No chosen orientation or diagonal is built in. -/
def Recurrent {T : Type} (K L : T → T → T) (o X U : T) :=
  ∃ M : T → T → Prop, (∀ x u, M x u → Reuse K L o M x u) ∧ M X U

theorem reuse_fixed (carry : ∀ X U, M X U → Reuse compactPoint negPoint po M X U) (X U : Pt F) :
    M X U ↔ Reuse compactPoint negPoint po M X U := by
  refine ⟨carry X U,?_⟩
  intro next
  apply (fixed_from_forward (reuse_update carry) X U).mpr
  refine ⟨next.1,?_⟩
  intro Y xy
  obtain ⟨V,_,mv,_,uv,_⟩ := next.2 Y Y xy xy
  exact ⟨V,mv,uv⟩

theorem turn_graph (sa : a† = -a) (sq : a*a = -𝟙) :
    let R := fun X U : Pt F => X≠po ∧ U=sm a X
    ∀ X U, R X U ↔ Reuse compactPoint negPoint po R X U := by
  intro R
  apply reuse_fixed
  rintro X U ⟨nx,rfl⟩
  exact copy_branch nx sa sq (fun _ ny => ⟨ny,rfl⟩)

theorem recurrent_read :
    Recurrent compactPoint negPoint po X U ↔
    X≠po ∧ ∃ a : F, a*a = -𝟙 ∧ a† = -a ∧ U=sm a X := by
  constructor
  · rintro ⟨M,forward,m⟩
    obtain ⟨a,sq,sk,e,_⟩ := reuse_turn forward m
    exact ⟨(forward _ _ m).1.1,a,sq,sk,e⟩
  rintro ⟨nx,a,sq,sk,e⟩
  exact ⟨fun Y V => Y≠po ∧ V=sm a Y,fun Y V => (turn_graph sk sq Y V).mp,nx,e⟩

/-- Membership has an observable description in the two tables.
    The diagonal comparison is a conclusion of the three-point test. -/
theorem recurrent_diagonal :
    Recurrent compactPoint negPoint po X U ↔
    Candidate compactPoint negPoint po X U ∧ compactPoint U U=compactPoint X X := by
  constructor
  · rintro ⟨_,carry,m⟩
    obtain ⟨a,sq,sk,rfl,_⟩ := reuse_turn carry m
    exact ⟨(carry _ _ m).1,preserve sq sk _ _⟩
  rintro ⟨c,e⟩
  obtain ⟨nx,a,_,sa,rfl⟩ := candidate_read.mp c
  have cube : cu (𝟙+h (sm a X) (sm a X))=cu (𝟙+h X X) := congrArg Prod.fst e
  have h0 := add_cancel (fixed_cube (by rw [cjA,cj1,read_diag_fixed])
    (by rw [cjA,cj1,read_diag_fixed]) cube)
  rw [h_sm_left,h_sm_right,←mulA,mulC (a*a†)] at h0
  have unit := mul_cancel (norm_ne nx) (h0.trans (mul1 _).symm)
  rw [sa,mul_neg] at unit
  exact recurrent_read.mpr ⟨nx,a,(neg_neg _).symm.trans (congrArg Neg.neg unit),sa,rfl⟩

/-- This relation contains every forward solution by its definition.
    It is itself a fixed point, including in the empty case. -/
theorem recurrent_fixed (X U : Pt F) :
    Recurrent compactPoint negPoint po X U ↔
    Reuse compactPoint negPoint po (Recurrent compactPoint negPoint po) X U := by
  refine reuse_fixed ?_ X U
  intro Y V recu
  obtain ⟨ny,a,sq,sk,rfl⟩ := recurrent_read.mp recu
  exact copy_branch ny sk sq (fun _ nz => recurrent_read.mpr ⟨nz,a,sq,sk,rfl⟩)

/-- A single original resolution at a live point suffices for a
    forward solution of the individual-link rule to keep all triangles. -/
theorem old_scale_iff (step : ∀ X U, M X U → Update compactPoint negPoint po M X U) (nz : Z≠po) :
    (∀ W, M Z W →
      History.Visible (Entries (compactPoint (F:=F))) pe pf (compactPoint Z Z) W) ↔
    (∀ X U, M X U → Reuse compactPoint negPoint po M X U) := by
  constructor
  · intro seen X U m
    obtain ⟨a,sq,sk,rfl,_,all⟩ := one_resolution step nz seen m
    exact copy_branch (step _ _ m).1.1 sk sq all
  intro carry W m
  have e := (recurrent_diagonal.mp ⟨M,carry,m⟩).2
  rw [←e]
  exact visible_self W

#print axioms Recurrent
#print axioms reuse_fixed
#print axioms turn_graph
#print axioms recurrent_read
#print axioms recurrent_diagonal
#print axioms recurrent_fixed
#print axioms old_scale_iff
end Concise.FieldModel.SectionGlue

import ProbeTable

/- The compact table of the constructed field has an explicit evaluator.
   Readability of every column is compatible with a missing limit. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Probes (Entries Reads)
variable {F : Type} [Fld F]

def compactPoint (x y : Pt F) : Pt F :=
  let a := 𝟙 + h x y
  ((a*a)*a, 𝟘)

theorem compact_graph (F : Type) [Fld F] :
    Agree (Dual (Q : Pt F → Pt F → Prop) pe true) (Entries compactPoint) := by
  have p := (model_tests F).1.geometry.spine
  intro x y z
  have read := formula_readout p (model_grid x.1 x.2) (model_grid y.1 y.2) z
  constructor
  · intro q
    obtain ⟨_,_,_,_,_,_,_,c,d,u,v,t,s,w,out⟩ := read.mp q
    obtain rfl := (model_adjoint_iff _ _).mp c
    obtain rfl := (model_adjoint_iff _ _).mp d
    obtain rfl := (model_times_iff _ _ _).mp u
    obtain rfl := (model_times_iff _ _ _).mp v
    obtain rfl := (model_plus_iff _ _ _).mp t
    obtain rfl := (model_plus_iff _ _ _).mp s
    obtain rfl := (model_times_iff _ _ _).mp w
    exact ((model_times_iff _ _ _).mp out).symm
  intro eq
  change compactPoint x y = z at eq
  subst z
  apply (formula_readout p (model_grid x.1 x.2) (model_grid y.1 y.2) _).mpr
  exact ⟨_,_,_,_,_,_,_,model_adjoint y.1,model_adjoint y.2,model_times _ _,model_times _ _,
    model_plus _ _,model_plus _ _,model_times _ _,model_times _ _⟩

theorem constructed_function :
    ∃ G : Pt Extension → Pt Extension → Pt Extension, Agree constructedTable (Entries G) :=
  ⟨compactPoint,compact_graph Extension⟩

theorem constructed_reads (y : Pt Extension) : Reads constructedTable y :=
  ⟨fun x => compactPoint x y,fun x => (compact_graph Extension x y _).mpr rfl⟩

theorem constructed_twin : TwinRepresentative (Links constructedTable) pe pf :=
  gap_twin (model_tests Extension) (model_return Extension).2 (model_twin Extension)

/- The graph itself passes every indicated return test. The missing
   grid condition cannot be obtained by choosing a different orientation. -/
theorem function_gap :
    let K := Entries (compactPoint (F:=Extension))
    let P := Links K
    Agree constructedTable K ∧ WholeComparison K ∧ CentreRoots K ∧
      ReturnsAt K pe pf po ∧ TwinRepresentative P pe pf ∧ (∀ y, Reads K y) ∧
      (∀ i, ¬ Restore (meaning P pe pf i) 1) ∧ ¬ Flow.ClosedTable K := by
  intro K P
  have g : Agree constructedTable K := compact_graph Extension
  obtain ⟨phase,val⟩ := phase_datum_iff.mp selected_phase.1
  have datum : PhaseDatum K pe pf po := phase_datum_iff.mpr
    ⟨move_phase_tests phase g.edges,fun x y z => (g x y z).symm.trans
      ((val x y z).trans (g.edges.dual pe true x y z))⟩
  have ret := datum_returns_at datum.1
  have whole := datum_full datum.1
  have eq : Equivalent Q P := fun x y => ((model_return Extension).2 x y).trans
    (or_congr (g.edges x y) (g.edges y x))
  have twin := gap_twin (model_tests Extension) eq (model_twin Extension)
  have read : ∀ y, Reads K y := Probes.entries_read _
  have nc : ¬ Flow.ClosedTable K := by
    intro closed
    obtain ⟨_,q,e,f,i,hq⟩ := (Probes.read_iff read).mp ⟨closed,whole⟩
    exact no_extension_realization ⟨q,e,f,i,hq.1,fun x y z => (g x y z).trans (hq.2 x y z)⟩
  exact ⟨g,whole,(roots_phase_datum ret).mpr datum,ret,twin,read,
    fun i grid => nc ((Probes.read_return_iff read).mpr ⟨pe,pf,po,i,ret,twin,grid⟩).1,nc⟩

/- The complexification has zero reciprocal at the origin. This also
   gives a total evaluator for the partner, including the null case. -/
theorem reciprocal_at_zero : Fld.inv (𝟘 : Extension) = 𝟘 := by
  apply Cplx.ext
  · exact zero_mul _
  · change -(𝟘 : Ground) * _ = 𝟘
    rw [neg_zero,zero_mul]

def reciprocalPoint (x y : Pt Extension) : Pt Extension :=
  let a := 𝟙 + -h x y
  (Fld.inv ((a*a)*a), 𝟘)

theorem reciprocal_graph :
    Agree (Dual (Q : Pt Extension → Pt Extension → Prop) pe false) (Entries reciprocalPoint) := by
  have g := model_tests Extension
  have p := g.1.geometry.spine
  have anchor := g.1.geometry.anchor
  intro x y z
  let a := 𝟙 + -h x y
  let d := (a*a)*a
  have pair : Projective.pairing Q pe x y (h x y,𝟘) :=
    pair_grid p (model_grid x.1 x.2) (model_grid y.1 y.2) (model_adjoint _) (model_adjoint _)
      (model_times _ _) (model_times _ _) (model_plus _ _)
  have cancel : h x y + a = 𝟙 := by
    unfold a
    rw [add_left_comm,addN,add0]
  have shift := (model_plus_iff (h x y) a pe).mpr (pair_eq cancel.symm rfl)
  have form : Projective.form Q pe false x y (a,𝟘) :=
    ⟨_,pair,(p.incidence.projective_plus p.moves _ _ _).mpr shift⟩
  have mul := p.incidence.projective_times p.moves
  have cube : Cube Q pe (a,𝟘) (d,𝟘) :=
    ⟨_,(mul _ _ _).mpr (model_times a a),(mul _ _ _).mpr (model_times (a*a) a)⟩
  have valid : Dual Q pe false x y (reciprocalPoint x y) := by
    refine ⟨_,form,_,cube,?_⟩
    change (NativeIncidencePlane.Origin Q (d,𝟘) ∧ NativeIncidencePlane.Origin Q (Fld.inv d,𝟘)) ∨
      Projective.inverse Q pe (d,𝟘) (Fld.inv d,𝟘)
    rcases Fld.dec d 𝟘 with zero|nz
    · rw [zero,reciprocal_at_zero]
      exact .inl ⟨p.origin,p.origin⟩
    exact .inr ((mul _ _ _).mpr ((model_times_iff d (Fld.inv d) pe).mpr (pair_eq (mulI nz).symm rfl)))
  obtain ⟨_,_,_,unique⟩ := dual_value p anchor (dilation_order p anchor g.2) false x y
  exact ⟨fun k => (unique _ valid).trans (unique _ k).symm,fun eq =>
    (show reciprocalPoint x y = z from eq) ▸ valid⟩

theorem function_partners :
    Partners (Entries compactPoint) (Entries reciprocalPoint) pe pf po := by
  have g : Agree constructedTable (Entries compactPoint) := compact_graph Extension
  obtain ⟨p,a,c,k⟩ := datum_iff.mp function_gap.2.2.2.1.datum
  have val := (partners_iff.mp selected_phase.2.2.1).2.2.2.2
  exact partners_iff.mpr ⟨p,a,c,k,fun x y z => (reciprocal_graph x y z).symm.trans
    ((val x y z).trans (g.edges.dual pe false x y z))⟩

#print axioms compactPoint
#print axioms compact_graph
#print axioms constructed_function
#print axioms constructed_reads
#print axioms constructed_twin
#print axioms function_gap
#print axioms reciprocal_at_zero
#print axioms reciprocalPoint
#print axioms reciprocal_graph
#print axioms function_partners
end Concise.FieldModel

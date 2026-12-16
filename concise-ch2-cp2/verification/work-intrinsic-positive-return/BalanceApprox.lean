import BalanceDifference
import BalanceTurn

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

open PhaseGrowth CycleForms

/-- The defect of the middle label is bounded by the original cubic
    increment times the diagonal and the current width. -/
theorem middle_error {v : Pt F} (sk : k† = -k) (norm : k*k†=(compactPoint v v).1)
    (n : Nat) :
    let s := limitsAt (invDiag v) n
    let i := k*s.2
    let e := cu (𝟙+(𝟙 + -(i*i†))) + -𝟙
    Cone e ∧ Cone ((cu two + -𝟙)*(compactPoint v v).1*(s.1 + -s.2) + -e) := by
  intro s i e
  obtain ⟨hq,small,_,inv⟩ := inv_data v
  obtain ⟨_,hl,_,_,_,prod⟩ := slope_facts hq n
  obtain ⟨gap,cap⟩ := slope_order hq small n
  have id : (compactPoint v v).1*(s.1*s.2)=𝟙 :=
    (congrArg (fun a => (compactPoint v v).1*a) prod).trans inv
  obtain ⟨pos,up,le⟩ := slope_unit_error (diag_order v).1 hl gap cap id
  have eq : i*i† = (compactPoint v v).1*(s.2*s.2) := (weighted_shift sk norm hl).2.1
  unfold e
  rw [eq,mulA (cu two + -𝟙)]
  exact cubic_error pos up le

theorem eventual_middle (uniq : Range.Unique (Entries (compactPoint (F:=F))))
    {v : Pt F} (sk : k† = -k) (norm : k*k†=(compactPoint v v).1)
    (ht : Cone t) (nt : t ≠ 𝟘) :
    ∃ n : Nat, ∀ j, n ≤ j →
      let i := k*(limitsAt (invDiag v) j).2
      let e := cu (𝟙+(𝟙 + -(i*i†))) + -𝟙
      Cone e ∧ Cone (t + -e) := by
  have h : Cone (cu (two : F) + -𝟙) := by
    rw [show cu (two : F) + -𝟙 = (two*two+two)+𝟙 by fring [cu,two]]
    exact cone_join (cone_join (cone_prod cone_two cone_two) cone_two) cone_one
  obtain ⟨hq,small,_⟩ := inv_data v
  obtain ⟨n,all⟩ := eventual_gap uniq hq small (cone_prod h (diag_order v).1) ht nt
  refine ⟨n,?_⟩
  intro j le
  obtain ⟨he,bound⟩ := middle_error sk norm j
  exact ⟨he,cone_chain (all j le) bound⟩

/-- One sequence obtained from a single pair of sections. Every
    sufficiently late stage works at any given positive tolerance. -/
theorem approach_return (uniq : Range.Unique (Entries (compactPoint (F:=F))))
    (rep : Reproducing F) :
    let K := Entries (compactPoint (F:=F))
    let Q := Links K
    ∃ (v : Pt F) (k : F), k† = -k ∧ k*k† = (compactPoint v v).1 ∧
      ∀ t : F, Cone t → t ≠ 𝟘 → ∃ n : Nat, ∀ j, n ≤ j →
        let i := k*(limitsAt (invDiag v) j).2
        i† = -i ∧ (∀ a b w, compact (sm i a) (boost b w) = boost a (compact (sm i b) w)) ∧
        ∃ x z y u b, x ≠ po ∧ x.1=𝟙 ∧ Cycle.Exchange Q pe pf x z ∧
          Cycle.Plane Q pe pf po x y ∧ Cycle.Plane Q pe pf po y u ∧
          K x z pe ∧ K u z pe ∧ K y z (b,𝟘) ∧ Cone (b + -𝟙) ∧ Cone (t + -(b + -𝟙)) := by
  intro K Q
  obtain ⟨v,k,sk,norm⟩ := skew_diagonal rep
  refine ⟨v,k,sk,norm,?_⟩
  intro t ht nt
  obtain ⟨n,all⟩ := eventual_middle uniq sk norm ht nt
  refine ⟨n,?_⟩
  intro j le i
  obtain ⟨neg,_,shifted⟩ := weighted_shift sk norm (slope_facts (inv_data v).1 j).2.1
  obtain ⟨nx,ex,m,n',left,right,mid⟩ := skew_cells neg
  exact ⟨neg,shifted,_,_,_,_,_,nx,rfl,ex,m,n',left,right,mid,all j le⟩

#print axioms middle_error
#print axioms eventual_middle
#print axioms approach_return
end Concise.FieldModel.SectionBalance

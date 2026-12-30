import BEnReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {E₀ : X → Prop}

/-- Pointwise multiplication at the original index. -/
def BPfTimes (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) (a v : X) : Prop :=
  ∃ x y, F a x ∧ G a y ∧ am_mul Q e o x y v

/-- At (p,a) multiply the prime incidence by the number of prime
    incidences in the very same row a. -/
def BPfCell (Q : X → X → Prop) (e o t p : X) : X → X → Prop :=
  BPfTimes Q e o (BODiv Q e o (BPgUnit Q e o t))
    (BLTerm Q e o (BAOnes Q e) (BPgUnit Q e o t) p)

theorem bpf_cells (w : rw_marked Q e o f M D P) (ht : rc_count Q e o t) :
    (∀ p, rc_count Q e o p → ¬ SameRow Q p o → BOData Q e o (BPfCell Q e o t p)) ∧
    (∀ a, rc_count Q e o a → ¬ SameRow Q a o →
      BOData Q e o (fun p v => BPfCell Q e o t p a v)) := by
  have unit := bpg_unit w ht
  have data := bo_repeat_data w unit
  refine ⟨fun _ hp np => bl_fold_product w data (bl_rows w (ba_ones w) unit hp np),?_⟩
  intro a ha na
  have flat : BOData Q e o (fun _ x => BODiv Q e o (BPgUnit Q e o t) a x) :=
    ⟨fun _ _ _ => data.1 a ha na,fun _ x _ _ => data.2.1 a x ha na,
      fun _ _ x y _ _ _ => data.2.2 a a x y ha na am_refl⟩
  exact bl_fold_product w flat (bl_cols w (ba_ones w) unit ha na)

/-- The p traversal at each fixed index gives precisely X(a)².
    Swapping the two traversals therefore computes its sum. -/
theorem bpf_square (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hn : rc_count Q e o n)
    (scan : BOScan Q e o (BPfTimes Q e o (BODiv Q e o (BPgUnit Q e o t))
        (BODiv Q e o (BPgUnit Q e o t))) o n q) :
    BOScan Q e o (fun p v => BOScan Q e o (BPfCell Q e o t p) o n v) o n q := by
  obtain ⟨rows,cols⟩ := bpf_cells w ht
  have left := bk_scan_data (R':=BPfCell Q e o t) w rows cols hn
  have right := bk_scan_data (R':=fun a p v => BPfCell Q e o t p a v) w cols rows hn
  obtain ⟨u,first⟩ := bo_exists w left (rc_null am_refl) hn
  obtain ⟨v,last⟩ := bo_exists w right (rc_null am_refl) hn
  have uv := bk_swap (R':=BPfCell Q e o t) w rows cols hn hn first last
  refine ba_fold_move w first (am_trans uv (bo_prefix w am_refl ?_ last scan am_refl))
  rintro a b h z ha na an' ab line ⟨x,y,bx,by',xy⟩
  have unit := bpg_unit w ht
  have data := bo_repeat_data w unit
  obtain ⟨c,ac⟩ := data.1 a ha na
  obtain ⟨d,ad⟩ := bo_exists w (bl_cols w (ba_ones w) unit ha na) (rc_null am_refl) hn
  obtain ⟨g,cg,weighted⟩ := bmd_slice_scan w (bsz_div_scan w (bpg_pos w) ac) ad
  have cy := am_trans (ba_fold_column w unit ha na an' ad ac) (data.2.2 a b c y ha na ab ac by')
  refine am_trans (am_rev (bo_forward w (cols a ha na) ?_ weighted line))
    (am_congr w cg xy (data.2.2 a b c x ha na ab ac bx) cy)
  rintro p i j hp np ⟨l,pl,cl⟩ ⟨r,s,ar,ps,rs⟩
  exact am_congr w cl rs (data.2.2 a a c r ha na am_refl ac ar)
    ((bl_cols w (ba_ones w) unit ha na).2.2 p p l s hp np am_refl pl ps)

#print axioms BPfTimes
#print axioms BPfCell
#print axioms bpf_cells
#print axioms bpf_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

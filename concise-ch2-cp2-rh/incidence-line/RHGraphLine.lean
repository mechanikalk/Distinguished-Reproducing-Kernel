import RHGraphPair

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

variable {A B C E G H I J N U V W Y Z : X}

variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {φ ψ ρ σ : α → X}

/-- If a nonzero real factor times a scalar is self-adjoint, the scalar
    is self-adjoint as well. -/
theorem graph_real_factor (w : rw_marked Q e o f M D P)
    (sm : am_star Q e o m m) (live : ¬ SameRow Q m o)
    (zm : am_mul Q e o z m p) (sp : am_star Q e o p p) :
    am_star Q e o z z := by
  obtain ⟨u,ru,zu,_⟩ := am_star_total w (ad_axis w zm)
  obtain ⟨v,um,_⟩ := am_total w ru m
  have same := am_star_congr w (ac_star_product w zu sm zm um) sp am_refl
  have rm := am_star_axis w sm
  exact am_star_move w zu am_refl
    ((am_cancel w live (aq_comm w um rm) (aq_comm w zm rm)).mpr same)

/-- A + d² M = 0 with A nonnegative and M positive forces d + d* = 0.
    This covers A=0 too. If d + d* were nonzero, then the reality of
    d(d+d*) = d² + N(d) would make d real. Both summands would vanish. -/
theorem graph_skew (w : rw_marked Q e o f M D P)
    (pa : ro_real_square Q e o a) (pm : ro_positive Q e o m)
    (dd : am_mul Q e o d d z) (zm : am_mul Q e o z m p)
    (ap : IntrinsicSum Q a p o) (dc : am_star Q e o d c) :
    IntrinsicSum Q d c o := by
  have sz := graph_real_factor w (ro_self w pm.1) pm.2 zm
    (ro_difference w (ro_self w pa) am_star_zero ap)
  have grp := an_group w
  obtain ⟨x,dx⟩ := grp.reversible.toProbeSum.total d c
  have sx := ap_star_add w dc (am_star_rev w dc) dx (an_swap w dx)
  rcases ro_cases w x with xo|live
  · exact (ag_rows w am_refl am_refl xo).mp dx
  obtain ⟨n,dn,_⟩ := am_total w (ad_axis w dd) c
  obtain ⟨b,db,_⟩ := am_total w (ad_axis w dd) x
  have split := ag_distrib w dx dd dn db
  have sn := ro_self w (rr_norm w dc dn)
  have sd := graph_real_factor w sx live db (ap_star_add w sz sn split split)
  have pp := ro_product w (show ro_real_square Q e o z from ⟨d,sd,dd⟩) pm.1 zm
  have po := (ro_proper w pa pp ap).2
  have zo := ((am_zero w zm).mp po).resolve_right pm.2
  have dz := ((am_zero w dd).mp zo).elim id id
  have cz := (aq_star_zero w dc).mpr dz
  exact (ag_rows w dz cz am_refl).mpr ((grp.reversible.toProbeSum.zero (ra_origin w) o).1)

/-- A null vector pairs to zero against itself. This uses no special
    feature of the relation R beyond membership of the witness. -/
theorem graph_null_line (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rs : Aligned Q e s) (sa : IntrinsicSum Q s a e) (ad : IntrinsicSum Q a d s)
    (idx : IndexSum Q o I F) (null : GraphNull Q e o K L d I F R) :
    Critical Q e o s := by
  have rd := az_diff_axis w (az_diff_axis w rs am_unit sa) rs ad
  obtain ⟨z,dd,_⟩ := am_total w rd d
  obtain ⟨c,_,dc,_⟩ := am_star_total w rd
  obtain ⟨φ,ρ,mem,⟨i,hi,live⟩,all⟩ := null
  obtain ⟨A,m,B,pA,pm,test,zm,ab⟩ :=
    graph_diagonal (φ:=φ) (ρ:=ρ) w k' l' dd idx (all φ ρ mem)
  have skew := graph_skew w pA ⟨pm,fun h => live (test.mp h i hi)⟩ dd zm ab dc
  exact (residual_line w rs sa ad dc skew).mp am_refl

/-- Every point on the line is realized by an entire graph. Over one
    index take all inputs and the graph of a scalar multiplier. -/
theorem graph_line_witness (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rs : Aligned Q e s) (sa : IntrinsicSum Q s a e) (ad : IntrinsicSum Q a d s)
    (line : Critical Q e o s) :
    ∃ (I : X → Prop) (F : (X → X → Prop) → X → Prop) (r : X),
      IndexSum Q o I F ∧ Aligned Q e r ∧
        GraphNull Q e o K L d I F (fun φ ρ => ∀ i, am_mul Q e o r (φ i) (ρ i)) := by
  have rd := az_diff_axis w (az_diff_axis w rs am_unit sa) rs ad
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨c,rc,dc,_⟩ := am_star_total w rd
  obtain ⟨x,dx⟩ := grp.reversible.toProbeSum.total d c
  have xo := (residual_line w rs sa ad dc dx).mpr line
  have skew := (ag_rows w am_refl am_refl xo).mp dx
  have idx := index_next (Q:=Q) (o:=o) (α:=e) index_empty (fun h => h.elim)
  refine ⟨_,_,d,idx,rd,(fun _ => e),(fun _ => d),fun _ => am_one_right w rd,
    ⟨e,.inr rfl,am_one_live w⟩,?_⟩
  intro ψ σ all
  obtain ⟨v,cv,_⟩ := am_total w rc (ψ e)
  obtain ⟨A,ds,_⟩ := ap_total w d (σ e)
  obtain ⟨B,dv,_⟩ := ap_total w d v
  obtain ⟨u,ab⟩ := grp.reversible.toProbeSum.total A B
  have sum := ad_right w grp skew (all e) cv am_zero_left
  have du := ah_add_right w ds dv sum ab
  have uo := (aq_star_zero w (aq_star w du (ap_zero w d))).mp am_refl
  have read := fun {x y r : X} => hs_decode_pair (x:=x) (y:=y) (a:=r) w k' l' am_refl
  exact ⟨o,o,rfl,⟨c,d,v,A,B,dc,am_one_right w rd,cv,read.mp ds,read.mp dv,
    (ag_rows w am_refl am_refl uo).mp ab⟩,(zero o).1⟩

#print axioms graph_real_factor
#print axioms graph_skew
#print axioms graph_null_line
#print axioms graph_line_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

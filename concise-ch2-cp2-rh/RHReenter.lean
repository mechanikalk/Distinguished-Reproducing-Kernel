import RHProbe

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

/-- Every pair admits four readings with a unique decoded scalar. -/
def ProbeLaws (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  ∀ x y, ∃ a u k l m n, ap_value Q e o x y a ∧ IntrinsicSum Q x x u ∧
    K x y k ∧ L x y l ∧ K u y m ∧ L u y n ∧
    ∀ b, DoubleProbe Q e o K L k l m n b ↔ b = a

/-- One reconstructed entry anchors the geometry of the contacts.
    The scalar readings use both faces and every name of the origin. -/
def ProbeReturn (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) : Prop :=
  ((Equivalent Q (Links K) ∧ ∃ a, ConstantRow K a e ∧ hs_rebuild K a a e) ∨
   (Equivalent Q (Links L) ∧ ∃ a, ConstantRow L a e ∧ hs_rebuild L a a e)) ∧
  ∀ o, Origin Q o → ProbeLaws Q e o K L

/-- The reconstructed entry supplies a marked frame up to the row of
    the mark. Rebase it without assuming separated scalar names. -/
theorem probe_mark {A : X → X → X → Prop} (links : Equivalent Q (Links A))
    (row : ConstantRow A a e) (hit : hs_rebuild A a a e) : rw_at Q e := by
  obtain ⟨i,p,g,N,B,C,_,coherent,w,_⟩ := hit
  have moved := rw_across (dc_rows w.1) (coherent e ⟨a,row⟩) am_refl am_refl w
  exact ⟨p,g,_,_,_,au_marked links.reverse moved⟩

/-- Compare x with the unit. If another name y has the same row as x,
    it gives a competing pairing for the very same observations. -/
theorem probe_pin (h : ProbeLaws Q e o K L) :
    DistinctAxis Q e := by
  intro x y rx yx
  obtain ⟨a,u,k,l,m,n,value,xx,kx,lx,ku,lu,only⟩ := h x e
  have xe : ap_value Q e o x e x :=
    ⟨rw_align rx,fun {_ _} hit => (value.2 hit).trans (value.2 (hs_exact_factor hit)).symm⟩
  have ye : ap_value Q e o x e y :=
    ⟨⟨x,rx,am_rev yx⟩,fun {t _} hit => (xe.2 hit).trans (yx t).symm⟩
  have xa := (only x).mp ⟨x,e,u,xx,kx,lx,ku,lu,xe⟩
  have ya := (only y).mp ⟨x,e,u,xx,kx,lx,ku,lu,ye⟩
  exact ya.trans xa.symm

/-- The reverse direction reads neither the stored geometry report nor
    the forward calculation of the four entries. -/
theorem probe_recover (h : ProbeReturn Q e K L) : Concise.ContactInput.datum Q := by
  have frame : rw_at Q e := by
    rcases h.1 with ⟨d,a,row,hit⟩|⟨d,a,row,hit⟩
    · exact probe_mark d row hit
    exact probe_mark d row hit
  obtain ⟨o,f,M,D,P,w⟩ := frame
  exact op_prior.mp (rw_comparison.mpr
    ⟨e,⟨o,f,M,D,P,w⟩,probe_pin (h.2 o (ra_origin w))⟩)

theorem probe_return (s : rax_solution Q e K L) (pin : DistinctAxis Q e) :
    ProbeReturn Q e K L := by
  constructor
  · obtain ⟨uk,ul⟩ := hs_exact_units s pin
    obtain ⟨faceK,faceL⟩ := hs_face_of s
    rcases (hs_input_faces s).mp s with d|d
    · obtain ⟨a,u⟩ := (uk e).mpr rfl
      exact .inl ⟨d,a,u,(hs_rebuild_kept faceK a a e).mpr (u a)⟩
    obtain ⟨a,u⟩ := (ul e).mpr rfl
    exact .inr ⟨d,a,u,(hs_rebuild_kept faceL a a e).mpr (u a)⟩
  intro j zero
  obtain ⟨o,f,M,D,P,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have same : SameRow Q j o := fun t =>
    ⟨fun q => (zero t q).elim,fun q => (ra_origin w t q).elim⟩
  have eq : j = o := pin (rw_exact pin (am_null w)) same
  subst j
  exact probe_total w pin k' l'

theorem probe_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e K L, hs_member K L (ProbeReturn Q e K L) := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  exact ⟨e,K,L,(hs_member_rule s _).mp (probe_return s pin)⟩

/-- The datum is equivalent to recording the global reading law
    together with the single reconstructed entry on either face. -/
theorem probe_iff : Concise.ContactInput.datum Q ↔
    ∃ e K L, hs_member K L (ProbeReturn Q e K L) := by
  refine ⟨probe_from_datum,?_⟩
  rintro ⟨_,_,_,record⟩
  exact probe_recover (hs_member_read record)

#print axioms probe_mark
#print axioms probe_pin
#print axioms probe_recover
#print axioms probe_return
#print axioms probe_from_datum
#print axioms probe_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

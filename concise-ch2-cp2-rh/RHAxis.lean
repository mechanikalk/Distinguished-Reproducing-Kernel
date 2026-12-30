import RHLabels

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

/-- The two-step reach test, a simultaneous return meeting the mark,
    and a shift to the mark. The transverse motion must carry both sets
    of labels literally. No comparison frame or decoded row is supplied. -/
def AxisReturn (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  (Equivalent Q (Links K) ∨ Equivalent Q (Links L)) ∧ ProbeLaws Q e o K L ∧
  (∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ Chain H H e a) ∧
  (∃ G, pmv_pair Q G G ∧ Chain G Q e e) ∧
  (∀ A, pmv_pair Q A A → KeepsLabels K A ∧ KeepsLabels L A) ∧
  ∃ f M D, pmx_map Q M ∧ M o e ∧ rw_step Q e f M ∧ sx_quiet Q e f ∧
    D f e ∧ Transport K D ∧ KeepsLabels L D

/-- Recover all the comparison tests in the original contact input.
    The same unit, distinguished label and shift survive this step. -/
theorem axis_frame (h : AxisReturn Q e o K L) :
    ∃ M, sgl_frame Q e o M ∧ ∀ A, pmv_pair Q A A → sgl_row Q e A := by
  obtain ⟨link,read,reach,⟨G,g,k,ek,ke⟩,keep,f,M,D,m,oe,split,quiet,fe,d,dl⟩ := h
  have pin : DistinctAxis Q e := probe_pin read
  have sym : ∀ x y, Q x y → Q y x := link.elim label_symmetry label_symmetry
  have carry : ∀ {A}, Transport K A → KeepsLabels L A → Bridge Q Q A := by
    intro A t l
    exact link.elim (fun b => label_bridge b t)
      (fun b => label_bridge b ⟨t.1,t.2.1,l⟩)
  have all : ∀ A, pmv_pair Q A A → sgl_row Q e A := by
    intro A p x u v eu xv
    obtain ⟨a,b⟩ := keep A p
    exact labels_return sym read (carry ⟨p.1.1,p.1.2.1,a⟩ b) a b eu xv
  have axis : sgl_axis Q e o := by
    intro a ra
    rcases reach a ra with z|⟨H,J,p,i,ei,ia⟩
    · exact .inl z
    obtain ⟨x,kx⟩ := p.2.1.1 k
    have ix := p.2.2 ei kx (sym _ _ ke)
    obtain ⟨y,xy,only⟩ := wa_positive pin ra p ei ia ix
    exact .inr ⟨H,J,x,y,p,⟨i,ei,ix⟩,xy,only⟩
  have edge := carry d dl
  refine ⟨M,⟨sym,m,oe,axis,f,D,quiet,edge,fe,?_,?_⟩,all⟩
  · intro x u v eu xv
    exact labels_return sym read edge d.2.2 dl eu xv
  intro x u xu
  rcases split x u xu with ok|⟨xe,rx|⟨t,a,V,ft,ut,br,xa,ra⟩⟩
  · exact .inl ok
  · have rk := rw_exact pin ((g.1.2.2 ek e).mp am_unit)
    have eq := pin rk (sgl_project axis xe ke (rw_exact pin rx) rk)
    subst x
    exact .inr ⟨ke,.inl ⟨rk,all G g e k k ek ek⟩⟩
  exact .inr ⟨xe,.inr ⟨t,a,V,ft,ut,br,xa,rw_exact pin ra⟩⟩

theorem axis_recover (h : AxisReturn Q e o K L) : Concise.ContactInput.datum Q := by
  obtain ⟨M,frame,all⟩ := axis_frame h
  exact sgl_literal.mpr ⟨e,o,M,frame,all⟩

/-- Produce the test with the original unit, contacts, origin and both faces. -/
theorem axis_return (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (sol : rax_solution Q e K L) : AxisReturn Q e o K L := by
  have ls := rw_restore w pin
  obtain ⟨sym,m,oe,axis,q,d,fe,_,step,_⟩ := ls_fixed.mp ls
  obtain ⟨same,all⟩ := ls_universal ls
  obtain ⟨dk,dl⟩ := return_labels w k l same
  refine ⟨(hs_input_faces sol).mp sol,probe_total w pin k l,?_,?_,
    fun A p => return_labels w k l (all A A p),f,M,D,m,oe,w.2.2.2.2.2.2.1,q,fe,
    ⟨d.left,d.right,dk⟩,dl⟩
  · intro a ra
    rcases axis a ra with z|⟨H,J,x,y,p,hit,xy,only⟩
    · exact .inl z
    exact .inr ⟨H,J,p,(sgl_witness p hit xy only).1⟩
  obtain ⟨x,xo⟩ := m.2.1 o
  have zero := ra_origin w
  obtain ⟨xe,diag⟩ := (step x o xo).resolve_left (fun p => p.elim (fun t h => zero t h.2))
  obtain ⟨rx,eq⟩ := diag.resolve_right (fun p => p.elim (fun t h => h.elim (fun _ r =>
    r.elim (fun _ h => zero t h.2.1))))
  obtain ⟨G,g,ex⟩ := (sgl_unit (ls_base ls) rx xe).mp eq
  exact ⟨G,g,x,ex,xe⟩

theorem axis_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o K L, hs_member K L (AxisReturn Q e o K L) := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  exact ⟨e,o,K,L,(hs_member_rule s _).mp (axis_return w pin k l s)⟩

theorem axis_iff : Concise.ContactInput.datum Q ↔
    ∃ e o K L, hs_member K L (AxisReturn Q e o K L) := by
  refine ⟨axis_from_datum,?_⟩
  rintro ⟨_,_,_,_,record⟩
  exact axis_recover (hs_member_read record)

/-- The recovered turns act on the original unit. Even if points have
    multiple names, every such motion preserves both sets of labels. -/
theorem axis_turns (h : AxisReturn Q e o K L) :
    (∀ H, RootMotion Q e H → KeepsLabels K H ∧ KeepsLabels L H) ∧
    ∃ i j, Origin Q o ∧ ¬ SameRow Q i j ∧
      (∀ k, (∃ H, RootMotion Q e H ∧ H e k) ↔ k = i ∨ k = j) ∧
      (∀ H J, RootMotion Q e H → RootMotion Q e J →
        ∀ a b, H e a → J e b → a ≠ b → ∀ x y z, H x y → J y z → SameRow Q x z) ∧
      ∀ H, RootMotion Q e H → ∀ x y u v z, H x y → H y u → H u v → H v z →
        SameRow Q x z ∧ (¬ SameRow Q x o →
          ¬ SameRow Q x y ∧ ¬ SameRow Q x u ∧ ¬ SameRow Q x v) := by
  obtain ⟨M,frame,all⟩ := axis_frame h
  obtain ⟨f,D,ls⟩ := ls_frame.mpr ⟨frame,all⟩
  obtain ⟨pin,P,w⟩ := rw_fixed.mp ls
  refine ⟨?_,turns_at w pin⟩
  intro H root
  obtain ⟨i,⟨_,en,ii⟩,_,_,mul⟩ := root_data w root
  obtain ⟨_,_,ij,_⟩ := am_star_total w (ad_axis w ii)
  obtain ⟨k,l⟩ := h.2.2.2.2.1 _ (pmv_of (an_simultaneous w en ii ij))
  exact ⟨fun xu yv => k (mul xu) (mul yv),fun xu yv => l (mul xu) (mul yv)⟩

#print axioms axis_turns
#print axioms axis_frame
#print axioms axis_recover
#print axioms axis_return
#print axioms axis_from_datum
#print axioms axis_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

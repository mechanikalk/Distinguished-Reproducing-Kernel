import FoldAdmitted
import SignedExactSingle
import IntrinsicRowsAcross

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open NativeIncidencePlane (Times)
open PencilMoves (zero_axis product_axis)
open Fibres ContactsTest Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

variable {Y : Type} {F : X → Y → Prop} {W : Y → Y → Y → Prop}
variable {E I O : Y}

/-- Paired motions preserve the answers in both orders even across a
    change of names which can identify points. -/
theorem hs_admitted_pair (g : Bridge (Links K) (Links W) F) (k : ir_carry F K W)
    (m : LinkedPair K M N) : LinkedPair W (ir_push F M) (ir_push F N) := by
  refine ⟨ir_line g m.1,ir_line g m.2.1,?_⟩
  rintro _ _ _ _ ⟨x,u,xa,uc,xu⟩ ⟨y,v,yb,vd,yv⟩ t
  obtain ⟨z,zt⟩ := g.right t
  obtain ⟨direct,rev⟩ := m.2.2 xu yv z
  exact ⟨(k xa yb zt).symm.trans (direct.trans (k uc vd zt)),
         (k yb xa zt).symm.trans (rev.trans (k vd uc zt))⟩

theorem hs_admitted_transport (g : Bridge (Links K) (Links W) F) (k : ir_carry F K W)
    (m : Transport K M) : Transport W (ir_push F M) := by
  refine ⟨ir_total g m.1,ir_onto g m.2.1,?_⟩
  rintro _ _ _ _ ⟨x,u,xa,uc,xu⟩ ⟨y,v,yb,vd,yv⟩ t
  obtain ⟨z,zt⟩ := g.right t
  exact (k xa yb zt).symm.trans ((m.2.2 xu yv z).trans (k uc vd zt))

/-- Transfer the actual trial with all three of its marks. Only names
    on the reference axis must be separated on the original carrier. -/
theorem hs_admitted_lift (g : Bridge (Links K) (Links W) F) (k : ir_carry F K W)
    (pin : DistinctAxis (Links K) e) (de : F e E) (df : F f I) (da : F o O)
    (w : Trial W E I O) : Trial K e f o := by
  have back : ir_carry (Reverse F) W K := fun a b c => (k a b c).symm
  have zero := (g.origin da).mpr w.2.1
  have send {x y : X} {a b : Y} (xa : F x a) (yb : F y b)
      (p : Partner K x y) : Partner W a b := by
    obtain ⟨_,_,h,r⟩ := p
    exact ⟨_,_,hs_admitted_pair g k h,_,_,xa,yb,r⟩
  refine ⟨?_,zero,⟨?_,?_⟩,?_,?_⟩
  · intro x
    obtain ⟨a,xa⟩ := g.left x
    exact (k da xa de).mpr (w.1 a)
  · intro x ax
    obtain ⟨a,xa⟩ := g.left x
    rcases w.2.2.1.1 a ((ir_aligned g de xa).mp ax) with rfl|⟨_,_,h,r⟩
    · exact .inl (pin (zero_axis zero) ((ir_push_row g xa da).mpr am_refl))
    exact .inr ⟨_,_,hs_admitted_pair g.flip back h,_,_,de,xa,r⟩
  · intro x y px py
    obtain ⟨a,xa⟩ := g.left x
    obtain ⟨b,yb⟩ := g.left y
    rcases w.2.2.1.2 a b (send de xa px) (send de yb py) with rfl|no
    · exact .inl (pin (rw_exact pin py.aligned) ((ir_push_row g xa yb).mpr am_refl))
    right
    rintro ⟨t,xt,yt⟩
    obtain ⟨c,tc⟩ := g.left t
    exact no ⟨c,(g.edge xa tc).mp xt,(g.edge yb tc).mp yt⟩
  · intro x
    obtain ⟨a,xa⟩ := g.left x
    obtain ⟨b,⟨_,m,ab⟩,align⟩ := w.2.2.2.1 a
    obtain ⟨y,yb⟩ := g.right b
    exact ⟨y,⟨_,hs_admitted_transport g.flip back m,_,_,xa,yb,ab⟩,
      (ir_aligned g de yb).mpr align⟩
  obtain ⟨_,m,ei,ie,stable⟩ := w.2.2.2.2
  refine ⟨_,hs_admitted_transport g.flip back m,⟨_,_,de,df,ei⟩,⟨_,_,df,de,ie⟩,?_⟩
  rintro _ _ _ _ live ⟨a,b,xa,yb,ab⟩ row px ⟨c,d,uc,vd,cd⟩
  exact (ir_push_row g uc vd).mpr (stable a b c d
    (fun z => live ((g.origin xa).mpr z)) ab ((ir_push_row g xa yb).mp row)
    (send xa uc px) cd)

/-- Starting from any selected pair, run the comparison on separated
    rows, then lift its trial to the original points and the same unit. -/
theorem hs_admitted_start (s : rax_solution Q e K L) (pin : DistinctAxis Q e) :
    ∃ f o, Trial K e f o := by
  obtain ⟨c,p,_⟩ := hs_exact_decode s pin (Links K) (.inl (fun _ _ => Iff.rfl))
  have idx := hs_name_index c (fun a _ => hs_name_axis c p a e)
  obtain ⟨Y,W,F,E,g,de,_,k,_,⟨i,b,r⟩,_⟩ := hs_name_separate c idx
  obtain ⟨f,df⟩ := g.right i
  obtain ⟨o,da⟩ := g.right b
  exact ⟨f,o,hs_admitted_lift g k p de df da r.1⟩

/-- A fixed table with a trial on the original points suffices. The
    given contacts can come from either face. There is no assumption
    that the trial produces an answer, or that such an answer agrees. -/
theorem hs_admitted_datum :
    Concise.ContactInput.datum Q ↔
      ∃ K : X → X → X → Prop,
        (Equivalent Q (Links K) ∨ Equivalent Q (Links (hs_mate K))) ∧
        (∀ x y z, hs_rebuild K x y z ↔ K x y z) ∧ ∃ e f o, Trial K e f o := by
  constructor
  · intro h
    obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
    obtain ⟨f,o,w⟩ := hs_admitted_start s pin
    have t := hs_replace_tables (U := K) s (fun _ _ _ => Iff.rfl) (hs_mates s).1
    exact ⟨K,(hs_input_faces t).mp t,hs_rebuild_kept (hs_face_of s).1,e,f,o,w⟩
  rintro ⟨K,side,fixed,e,f,o,w⟩
  have valid : hs_face K := hs_rebuild_fixed.mpr ⟨⟨o,e,e,w.1 e⟩,fixed⟩
  have pin : DistinctAxis (Links K) e := (hs_admitted_axis valid w).1
  rcases hs_face_at valid ⟨o,w.1⟩ with ⟨_,s⟩|⟨_,s⟩
  · exact (hs_exact_decode s pin Q side).2.2
  exact (hs_exact_decode s pin Q (side.elim Or.inr Or.inl)).2.2

#print axioms hs_admitted_pair
#print axioms hs_admitted_transport
#print axioms hs_admitted_lift
#print axioms hs_admitted_start
#print axioms hs_admitted_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

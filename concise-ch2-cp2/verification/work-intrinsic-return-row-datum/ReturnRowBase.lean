import ReturnOneRecovery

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}
/-- Use row agreement for the exceptional point and row distinction
    for the two readings of the fixed motion. -/
def rw_grid (Q : X → X → Prop) (e o : X) (D P : X → X → Prop) :=
  (∃ T i j, pmv_pair Q P T ∧ P e i ∧ T j e ∧ ¬ SameRow Q i j) ∧
  ∀ a, Aligned Q e a → SameRow Q a o ∨
    ∃ H J i u v, pmv_pair Q H J ∧ H e i ∧ H i a ∧ D e u ∧ D i v ∧ H u v ∧
      (Q a e → Chain H H a e) ∧ op_path P (Chain H H) (Chain J J) e a

def rw_step (Q : X → X → Prop) (e f : X) (M : X → X → Prop) :=
  ∀ x u, M x u →
    (∃ t, Radial Q e t ∧ Q u t) ∨ Q x e ∧
      (Aligned Q e x ∨
        ∃ t a V, Radial Q f t ∧ Q u t ∧ Bridge Q Q V ∧ V x a ∧ Aligned Q e a)

def rw_marked (Q : X → X → Prop) (e o f : X) (M D P : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧
    sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ rw_step Q e f M ∧ rw_grid Q e o D P

def rw_at (Q : X → X → Prop) (e : X) :=
  ∃ o f M D P, rw_marked Q e o f M D P

theorem rw_align (r : Radial Q e a) : Aligned Q e a := ⟨a,r,fun _ => Iff.rfl⟩

theorem rw_exact (dist : DistinctAxis Q e) (h : Aligned Q e a) : Radial Q e a := by
  obtain ⟨t,r,w⟩ := h
  exact (dist r (fun k => (w k).symm)).symm ▸ r

theorem rw_weaken (s : ws_step Q e f M) : rw_step Q e f M := by
  intro x u xu
  rcases s _ _ xu with hit|⟨xe,r|⟨t,a,V,r,ut,d,xa,ra⟩⟩
  · exact .inl hit
  · exact .inr ⟨xe,.inl (rw_align r)⟩
  exact .inr ⟨xe,.inr ⟨t,a,V,r,ut,d,xa,rw_align ra⟩⟩

theorem rw_strengthen (dist : DistinctAxis Q e) (s : rw_step Q e f M) : ws_step Q e f M := by
  intro x u xu
  rcases s _ _ xu with hit|⟨xe,r|⟨t,a,V,r,ut,d,xa,ra⟩⟩
  · exact .inl hit
  · exact .inr ⟨xe,.inl (rw_exact dist r)⟩
  exact .inr ⟨xe,.inr ⟨t,a,V,r,ut,d,xa,rw_exact dist ra⟩⟩

theorem rw_of (w : ls_marked Q e o f M D) (phase : op_phase Q e P) :
    rw_marked Q e o f M D P := by
  have base := ls_base w
  have dist : DistinctAxis Q e := w.2.2.2.2.2.2.2.1
  obtain ⟨_,⟨T,i,j,p,ei,je,ne⟩,g⟩ := op_build w phase
  have ri := (ls_image base ((cpx_pairs base).1 _ _ p) ei).1
  obtain ⟨sym,m,oe,q,d,fe,s,_⟩ := w
  refine ⟨sym,m,oe,q,d,fe,rw_weaken s,⟨_,_,_,p,ei,je,
    fun row => ne (ent_row_pin base ri row).symm⟩,?_⟩
  intro a ra
  rcases g a (rw_exact dist ra) with rfl|t
  · exact .inl (fun _ => Iff.rfl)
  exact .inr t

theorem rw_base (w : rw_marked Q e o f M D P) (dist : DistinctAxis Q e) :
    cpx_base Q e o M := by
  obtain ⟨sym,m,oe,q,d,fe,s,_,g⟩ := w
  apply wa_stage sym m oe _ q d fe (rw_strengthen dist s)
  refine ⟨dist,?_⟩
  intro a ra
  rcases g a (rw_align ra) with row|⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,_⟩
  · exact .inl (dist ra (fun t => (row t).symm)).symm
  exact .inr ⟨H,J,i,u,v,p,ei,ia,eu,iv,uv⟩

theorem rw_restore (w : rw_marked Q e o f M D P) (dist : DistinctAxis Q e) :
    ls_marked Q e o f M D := by
  have b := rw_base w dist
  obtain ⟨sym,m,oe,q,d,fe,s,⟨T,i,j,p,ei,je,ne⟩,g⟩ := w
  have phase : op_phase Q e P :=
    ⟨T,i,j,p,ei,je,fun eq => ne (eq ▸ (show SameRow Q i i from fun _ => Iff.rfl))⟩
  have split : ∀ a, Radial Q e a → a=o ∨
      ∃ H J i u v, pmv_pair Q H J ∧ H e i ∧ H i a ∧ D e u ∧ D i v ∧ H u v ∧
        (Q a e → Chain H H a e) ∧ op_path P (Chain H H) (Chain J J) e a :=
    fun a ra => (g a (rw_align ra)).imp (fun row => (dist ra (fun t => (row t).symm)).symm) id
  have part : ls_partial Q e o f M D := by
    refine ⟨sym,m,oe,q,d,fe,rw_strengthen dist s,dist,?_⟩
    intro a ra
    rcases split a ra with eq|⟨H,J,k,u,v,h,r,t,eu,kv,uv,cy,_⟩
    · exact .inl eq
    exact .inr ⟨H,J,k,u,v,h,r,t,eu,kv,uv,fun ao => cy ((pt_incoming b a).mp ao).2⟩
  apply ((op_independent part).2 P phase).mpr
  intro a ra
  rcases split a ra with eq|⟨H,J,k,u,v,h,r,t,_,_,_,_,path⟩
  · exact .inl eq
  exact .inr ⟨_,_,pmv_join h h,⟨k,r,t⟩,path⟩

theorem rw_fixed : ls_marked Q e o f M D ↔ DistinctAxis Q e ∧ ∃ P, rw_marked Q e o f M D P := by
  constructor
  · intro w
    obtain ⟨P,ph⟩ := (op_independent (ls_forget w)).1
    exact ⟨w.2.2.2.2.2.2.2.1,P,rw_of w ph⟩
  exact fun ⟨d,_,h⟩ => rw_restore h d

theorem rw_pointed :
    (∃ K L, rf_solution Q e K L) ↔ rw_at Q e ∧ DistinctAxis Q e := by
  apply ls_pointed.symm.trans
  constructor
  · rintro ⟨o,M,f,D,w⟩
    obtain ⟨s,P,r⟩ := rw_fixed.mp w
    exact ⟨⟨o,f,M,D,P,r⟩,s⟩
  exact fun ⟨⟨o,f,M,D,P,r⟩,s⟩ => ⟨o,M,f,D,rw_restore r s⟩

#print axioms rw_grid
#print axioms rw_step
#print axioms rw_marked
#print axioms rw_at
#print axioms rw_align
#print axioms rw_exact
#print axioms rw_weaken
#print axioms rw_strengthen
#print axioms rw_of
#print axioms rw_base
#print axioms rw_restore
#print axioms rw_fixed
#print axioms rw_pointed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

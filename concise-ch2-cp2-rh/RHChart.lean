import RHNative
import RHReenter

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

open OrbitPlane.Polar
variable {K L U V : X → X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {A B C : Y} {F : Y → X}

/-- Keep a presentation of the actual compact table by flags. The map
    reaches every old name and carries the unit and all three entries. -/
def Presented (K : X → X → X → Prop) (e : X)
    (R : Y → Y → Prop) (A B C : Y) (F : Y → X) : Prop :=
  (∀ x, ∃ y, F y = x) ∧ F A = e ∧ Drawing R A B C ∧ Agree (Dual R A true) (Table K F)

theorem presented_at (cont : hs_ongoing Q e K L) :
    ∃ (Y : Type) (R : Y → Y → Prop) (A B C : Y) (F : Y → X), Presented K e R A B C F := by
  obtain ⟨shared,thin⟩ := hs_ongoing_iff.mp cont
  obtain ⟨sol,pin⟩ := hs_shared_recover shared
  obtain ⟨t,d,_⟩ := hs_exact_decode sol pin (Links K) (.inl (fun _ _ => Iff.rfl))
  obtain ⟨o,f,M,D,P,w,k,_⟩ := au_criterion.mp (rax_solution_iff.mp t)
  obtain ⟨j,st,ag⟩ := hs_compact_projective w d (hs_face_order sol).1 thin k
  have p := weak_sketch_iff.mp st.1
  have anc := st.from_contact
  have ab : Abelian (Links K) e j := (commute_abelian p).mp st.2.1
  refine ⟨Flag (Links K) e j,FlagPlane (Links K) e j,east p,north p,center p,
    Flag.point,(flag_lift p).onto,rfl,flag_drawing p anc ab,?_⟩
  intro x y z
  exact (dual_on_flags p anc true x y z).trans (ag x.point y.point z.point).symm

theorem presented_again (chart : Presented K e R A B C F) (same : Agree U K) :
    Presented U e R A B C F :=
  ⟨chart.1,chart.2.1,chart.2.2.1,fun x y z =>
    (chart.2.2.2 x y z).trans (same (F x) (F y) (F z)).symm⟩

/-- The original frame supplies the interchange witnesses even if
    the later tests forget the common comparison of both steps. -/
theorem frame_interchange (w : rw_marked Q e o f M D P) :
    dc_marked Q e o f M D P := by
  obtain ⟨sym,move,oe,q,br,fe,step,mark,grid⟩ := w
  refine ⟨sym,move,oe,q,br,fe,step,mark,?_⟩
  intro x rx
  rcases grid x rx with z | ⟨H,J,i,_,_,pair,ei,ix,_,_,_,again,path⟩
  · exact .inl z
  exact .inr ⟨H,J,i,pair,ei,ix,again,path⟩

#print axioms presented_at
#print axioms presented_again
#print axioms frame_interchange
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

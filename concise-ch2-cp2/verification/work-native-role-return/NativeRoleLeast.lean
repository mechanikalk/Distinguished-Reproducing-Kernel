import NativeRoleUnion
import NativeRoleReturn

/-! Compare competing tables at the same marked incidence. Require only one observed return. Their least table is forced. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

def Returning (Q : X → X → Prop) (K : X → X → X → Prop) (e f o : X) :=
  DiagonalClosed Q K e f o ∧ HasReturn Q K e f o

def MinimalReturn (Q : X → X → Prop) (K : X → X → X → Prop) (e f o : X) :=
  Returning Q K e f o ∧ ∀ L, Returning Q L e f o → Subtable L K → Subtable K L

def Necessary (Q : X → X → Prop) (e f o x y z : X) :=
  ∀ L, Returning Q L e f o → L x y z

theorem Observed.returning (g : Observed Q K e f o) (hit : Recognized K Q) :
    Returning Q K e f o := by
  obtain ⟨h,t,tick,stop,run⟩ := g.path
  exact ⟨g.rebuild hit,t,(g.2.2.2 e e t).mpr ⟨h,t,h,tick,stop,tick,run.diagonal⟩,stop⟩

theorem Observed.least (g : Observed Q K e f o) (r : Returning Q L e f o) : Subtable K L := by
  obtain ⟨v,u,k,ret⟩ := r
  obtain ⟨_,_,only⟩ := exhaustion_rigid v.1.spine v.1.contact ((v.1.table u).mp ret)
  intro x y z h
  obtain ⟨j,t,b,tick,stop,cell,path⟩ := (g.2.2.2 x y z).mp h
  have eq := only t ((g.table t).mp stop)
  exact (v.1.2.2.2 x y z).mpr ⟨j,t,b,tick,eq.symm ▸ k,cell,path⟩

theorem renew_observed (d : DualTests Q e f o) :
    Observed Q (Renew Q e f o) e f o :=
  observed_of_datum (renew_datum d) (renew_output d).1.near.edges

theorem renew_returning (d : DualTests Q e f o) :
    Returning Q (Renew Q e f o) e f o := by
  have v := renew_observed d
  exact v.returning (v.tests_iff.mpr d)

theorem necessary_renew (d : DualTests Q e f o) : Agree (Necessary Q e f o) (Renew Q e f o) :=
  fun x y z => ⟨fun proof => proof _ (renew_returning d),
    fun h _ v => (renew_observed d).least v x y z h⟩

theorem minimal_observed_iff :
    MinimalReturn Q K e f o ↔ Observed Q K e f o ∧ Recognized K Q := by
  constructor
  · rintro ⟨r,no⟩
    have d := r.1.tests
    have lo := (renew_observed d).least r
    have hi := no _ (renew_returning d) lo
    have eq : Agree K (Renew Q e f o) := fun x y z => ⟨hi x y z,lo x y z⟩
    have u := survey_change (renew_output d).1 (L:=K) (fun x y z => (eq x y z).symm)
    exact ⟨⟨r.1.1.1,r.1.1.2.1,r.1.1.2.2.1,fun x y z =>
      (eq x y z).trans (u.observe x y z).symm⟩,r.1.2⟩
  rintro ⟨v,h⟩
  exact ⟨v.returning h,fun _ r _ => v.least r⟩

theorem minimal_role_iff :
    MinimalReturn Q K e f o ↔ RoleFixed K e f o ∧ Equivalent Q (KernelEdges K) :=
  minimal_observed_iff.trans (observed_recognized_iff.trans (and_congr role_fixed_iff.symm Iff.rfl))

theorem minimal_is_least (g : MinimalReturn Q K e f o) :
    Agree K (Necessary Q e f o) :=
  fun x y z => ⟨fun k _ v => (minimal_observed_iff.mp g).1.least v x y z k,
    fun proof => proof _ g.1⟩

#print axioms Returning
#print axioms MinimalReturn
#print axioms Necessary
#print axioms Observed.returning
#print axioms Observed.least
#print axioms renew_observed
#print axioms renew_returning
#print axioms necessary_renew
#print axioms minimal_observed_iff
#print axioms minimal_role_iff
#print axioms minimal_is_least
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

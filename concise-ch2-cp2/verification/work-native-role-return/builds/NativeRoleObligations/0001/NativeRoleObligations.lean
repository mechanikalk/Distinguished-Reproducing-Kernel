import NativeRoleLevels

/-! Only a single returning diagonal witness needs to be propagated. Competing supersets may have arbitrary extra labels and need no symmetry hypothesis. -/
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

def CarriesWitness (Q : X → X → Prop) (L : X → X → X → Prop) (e f o : X) :=
  ∃ t, Exhaustion Q e f o t ∧ Subtable (Evolve Q e f o (fun s => s=t)) L

def Obligatory (Q : X → X → Prop) (e f o x y z : X) :=
  ∀ L, CarriesWitness Q L e f o → L x y z

theorem Returning.carries (g : Returning Q K e f o) : CarriesWitness Q K e f o := by
  obtain ⟨v,t,k,h⟩ := g
  refine ⟨t,(v.1.table t).mp h,?_⟩
  rintro x y z ⟨j,s,b,tick,rfl,cell,path⟩
  exact (v.1.2.2.2 x y z).mpr ⟨j,_,b,tick,k,cell,path⟩

theorem Observed.forced (g : Observed Q K e f o) (r : CarriesWitness Q L e f o) :
    Subtable K L := by
  obtain ⟨u,ret,v⟩ := r
  obtain ⟨_,_,only⟩ := exhaustion_rigid g.spine g.contact ret
  intro x y z h
  obtain ⟨j,t,b,tick,stop,cell,path⟩ := (g.2.2.2 x y z).mp h
  exact v x y z ⟨j,t,b,tick,only t ((g.table t).mp stop),cell,path⟩

theorem obligatory_renew (d : DualTests Q e f o) :
    Agree (Obligatory Q e f o) (Renew Q e f o) :=
  fun x y z => ⟨fun h => h _ (renew_returning d).carries,
    fun h _ v => (renew_observed d).forced v x y z h⟩

theorem Founded.all_witnesses (g : Founded K e f o) :
    Agree K (Obligatory (Participation K) e f o) :=
  fun x y z => (g.fixed.observed.renew x y z).trans (obligatory_renew g.fixed.tests x y z).symm

theorem obligatory_arithmetic (v : ∃ L, Alternative Q L e f o) :
    ProjectedLaws Q e f o (Obligatory Q e f o) :=
  projected_laws (alternatives_exist.mp v) (obligatory_renew (alternatives_exist.mp v))

#print axioms CarriesWitness
#print axioms Obligatory
#print axioms Returning.carries
#print axioms Observed.forced
#print axioms obligatory_renew
#print axioms Founded.all_witnesses
#print axioms obligatory_arithmetic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

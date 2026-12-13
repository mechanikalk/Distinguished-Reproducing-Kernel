import NativeProjectiveBalanceExpression

/-! The return law on a reduced table implies unique recovery of a full table and preservation of the entire paired action system. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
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
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def Returns (J : X → X → X → Prop) :=
  Markable J ∧ Agree J (Extract (Expand J)) ∧
    ∀ o e, ConstantRow J o e → Survives J (Expand J) o

theorem extract_under (h : Agree K L) : Agree (Extract K) (Extract L) := by
  intro x y z
  exact and_congr (h _ _ _) (exists_congr fun u => exists_congr fun v =>
    and_congr (forall_congr' fun t => h u t v) Iff.rfl)

theorem Recovered.returns (h : Recovered K) : Returns (Extract K) := by
  obtain ⟨_,_,_,m⟩ := h
  exact ⟨m.extract.markable,extract_under m.expand,fun o e row M N a =>
    action_under m.expand (m.reproduction.2.2 o e row M N a)⟩

theorem Returns.admits (h : Returns K) (m : Frame K e f o) (r : ConstantRow K o e) :
    Admits K e f o :=
  ⟨m,fun x y z k => ((h.2.1 x y z).mp k).1 e f o m r⟩

theorem Returns.full (h : Returns K) (m : Frame K e f o) (r : ConstantRow K o e) :
    Fixed (Expand K) e f o := by
  have d := h.admits m r
  have g : Agree (Expand K) (Expand K) := fun _ _ _ => Iff.rfl
  exact d.closes g (keep d g (h.2.2 o e r))

theorem Returns.recovers (h : Returns K) : Recovered (Expand K) := by
  obtain ⟨e,f,o,m,r⟩ := h.1
  exact ⟨_,_,_,h.full m r⟩

theorem Recovered.same (h : Recovered K) (j : Recovered L)
    (g : Agree (Extract K) (Extract L)) : Agree K L := by
  have a := (reproduction_iff.mpr h).2.1
  have b := (reproduction_iff.mpr j).2.1
  obtain ⟨_,_,_,m⟩ := h
  obtain ⟨_,_,_,n⟩ := j
  have t := reread_under g.edges (fun x z => forall_congr' fun y => g x y z)
  exact fun x y z => (a x y z).trans ((m.extract.returned x y z).trans
    ((t x y z).trans ((n.extract.returned x y z).symm.trans (b x y z).symm)))


theorem Returns.unique (h : Returns K) :
    ∃ L, Recovered L ∧ Agree K (Extract L) ∧
      ∀ B, Recovered B → Agree K (Extract B) → Agree B L :=
  ⟨_,h.recovers,h.2.1,fun _ b g => b.same h.recovers
    (fun x y z => (g _ _ _).symm.trans (h.2.1 x y z))⟩

theorem Returns.binary (h : Returns K) : Agree K (Extract K) := by
  have a := extract_under h.2.1
  exact fun x y z => (h.2.1 x y z).trans
    ((extract_idempotent (Expand K) x y z).symm.trans (a x y z).symm)

theorem Returns.gap (h : Returns K) (m : Frame K e f o) (r : ConstantRow K o e)
    (z : X) : ¬ K e e z :=
  fun k => (h.full m r).gap z ((h.2.1 _ _ _).mp k)

theorem Returns.actions (h : Returns K) (m : Frame K e f o) (r : ConstantRow K o e)
    (M N : X → X → Prop) : Action K o M N ↔ Action (Expand K) o M N :=
  ⟨h.2.2 o e r M N,fun a => action_under (fun _ _ _ => (h.2.1 _ _ _).symm)
    (((h.full m r).actions M N).mp a)⟩

#print axioms Returns
#print axioms extract_under
#print axioms Recovered.returns
#print axioms Returns.admits
#print axioms Returns.full
#print axioms Returns.recovers
#print axioms Recovered.same
#print axioms Returns.unique
#print axioms Returns.binary
#print axioms Returns.gap
#print axioms Returns.actions
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance

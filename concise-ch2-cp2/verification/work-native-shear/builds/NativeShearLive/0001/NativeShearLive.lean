import NativeShearFeedback

/-! An inactive unit forces silence. Resolution then collapses all
points, including the two columns and the origin. The generated seed
supplies a reading there, forcing an incidence by feedback. -/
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
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


theorem Replays.active (h : Replays Q e f o) : ¬ Origin Q e := by
  intro he
  have silent (x : X) : Origin Q x := fun y q => h.1.active ⟨x,y,q⟩ he
  have same (x : X) : Same Q e x e :=
    fun t _ => ⟨fun u => (silent x t u).elim,fun u => (he t u).elim⟩
  obtain ⟨_,_,_,resolve⟩ := h.1.read e
  have single (x : X) : x=e :=
    (resolve x (fun t _ _ => silent x t) (same x)).trans
      (resolve e (fun t _ _ => he t) (same e)).symm
  have dil : Dilation Q Eq :=
    ⟨fun x => ⟨x,rfl⟩,fun v => .inl v,fun {k _ _ _ _} nk _ _ _ => (nk (silent k)).elim⟩
  have sc : ProjectiveScale Q e e e e := ⟨.inl rfl,Eq,e,dil,rfl,rfl,fun _ => Iff.rfl⟩
  have sum : ProbeSum Q (fun _ _ _ => True) :=
    ⟨fun _ _ => ⟨e,trivial⟩,fun _ _ => ⟨trivial,trivial⟩,
      fun {k _ _ _ _ _ _} nk _ _ _ _ => (nk (silent k)).elim⟩
  have df : Deflect Q e e e e e := ⟨e,e,fun _ _ => Iff.rfl,sc,_,sum,trivial⟩
  have follow : Follow Q e e e e := by
    intro u v _
    rw [single u,single v]
    exact ⟨e,df,sc⟩
  have relay : Relay Q e e e e e := ⟨e,e,df,follow,sc⟩
  have entry (x y z : X) : Recorded Q e f x y z := by
    rw [single f,single x,single y,single z]
    exact ⟨e,e,relay,relay,fun _ d => d.seed⟩
  exact he e (h.2.2 e e (.inl rfl) (entry e e o) (fun y => entry o y e))

theorem Replays.spine (h : Replays Q e f o) : Spine Q e f o :=
  MotionSketch.spine ⟨h.1,h.2.1,h.active⟩

#print axioms Replays.active
#print axioms Replays.spine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

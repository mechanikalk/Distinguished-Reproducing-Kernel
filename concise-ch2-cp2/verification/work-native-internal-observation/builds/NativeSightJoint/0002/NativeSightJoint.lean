import NativeSightResponse

/-! Joint agreement forces all the silent substitutions to be actual table motions. Row indistinguishability persists through every stage of a scan. -/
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

theorem Variation.symm (h : Variation K e f x y) : Variation K e f y x :=
  h.imp Role.symm fun t => ⟨flip t.1,flip t.2⟩

theorem variation_self (K : X → X → X → Prop) (e f x : X) : Variation K e f x x :=
  .inl (.inl rfl)

theorem Reflects.motion (m : Reflects K) (w : Window K e f o) :
    Transport K (Variation K e f) := by
  have pull {x y u v z : X} (a : Variation K e f x u) (b : Variation K e f y v) (t : K u v z) :
      K x y z := (m.repeat w x y z).mpr ⟨_,_,a,b,(m.read w u v z).mp t⟩
  exact ⟨fun x => ⟨x,variation_self _ _ _ x⟩,fun x => ⟨x,variation_self _ _ _ x⟩,
    fun a b _ => ⟨pull a.symm b.symm,pull a b⟩⟩

theorem Reflects.roles (m : Reflects K) : RoleAction K := by
  obtain ⟨_,_,_,w⟩ := m.window
  exact role_transport_iff.mpr ⟨fun x => ⟨x,.inl rfl⟩,fun x => ⟨x,.inl rfl⟩,
    fun a b => (m.motion w).2.2 (.inl a) (.inl b)⟩

theorem Reflects.joint (m : Reflects K) (w : Window K e f o) (x y : X)
    (l : Same (Links K) e x y) (r : Same (Links K) f x y) : SameRow (Links K) x y :=
  fun t => (Transport.links (m.motion w)).edge (.inr ⟨l,r⟩) (variation_self K e f t)

theorem Reflects.admits (m : Reflects K) : AdmitsRoles (Links K) K :=
  ⟨fun _ _ => Or.inl,fun _ _ => links_swap,
    fun s t => (Transport.links (role_transport_iff.mp m.roles)).edge s (show Role K t t from .inl rfl)⟩

theorem Reflects.incidence (m : Reflects K) : Equivalent (Participation K) (Links K) :=
  fun _ _ => ⟨m.admits.least,fun v => v.elim participate (fun j => participate_reverse (participate j))⟩

theorem Reflects.rows (m : Reflects K) : Transport K (SameRow (Links K)) := by
  obtain ⟨i,j',_,w⟩ := m.window
  have j {x y} (s : SameRow (Links K) x y) : Variation K i j' x y :=
    .inr ⟨fun t _ => s t,fun t _ => s t⟩
  exact ⟨fun x => ⟨x,fun _ => Iff.rfl⟩,fun x => ⟨x,fun _ => Iff.rfl⟩,
    fun a b => (m.motion w).2.2 (j a) (j b)⟩

theorem Reflects.thin (m : Reflects K) : Thin (Links K) := by
  obtain ⟨e,f,o,w⟩ := m.window
  obtain ⟨_,t⟩ := sight_run ((m.read w o e e).mp (w.1 e))
  exact fun a => run_persists t m.rows (fun _ _ _ g z _ => g z) a

#print axioms Variation.symm
#print axioms variation_self
#print axioms Reflects.motion
#print axioms Reflects.roles
#print axioms Reflects.joint
#print axioms Reflects.admits
#print axioms Reflects.incidence
#print axioms Reflects.rows
#print axioms Reflects.thin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

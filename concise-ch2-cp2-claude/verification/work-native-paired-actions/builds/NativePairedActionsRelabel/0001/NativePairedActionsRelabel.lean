import NativePairedActionsScan

/-! The chord construction depends only on incidence. All congruences here are entrywise, without identifying functions from pointwise equivalence. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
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

theorem join_under (g : Equivalent Q P) : Join Q e x y z ↔ Join P e x y z :=
  and_congr (g.radial _ _) (and_congr (g.radial _ _)
    (and_congr (g.radial _ _) (g.sum _ _ _)))

theorem send_under (g : Equivalent Q P) : Send Q e x y z ↔ Send P e x y z :=
  and_congr (g.radial _ _) (exists_congr fun _ => and_congr (g.dilation _) Iff.rfl)

theorem width_under (g : Equivalent Q P) : Width Q e x w ↔ Width P e x w :=
  exists_congr fun _ => and_congr (send_under g) (join_under g)

theorem chord_under (g : Equivalent Q P) : Chord Q e x w u v t z ↔ Chord P e x w u v t z :=
  and_congr (width_under g) (and_congr (width_under g)
    (and_congr (join_under g) (and_congr (not_congr (g.origin _)) (join_under g))))

theorem balance_under (g : Equivalent Q P) : Balance Q e w v t i z ↔ Balance P e w v t i z :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (send_under g) (and_congr (send_under g)
      (and_congr (send_under g) (send_under g)))

theorem density_under (g : Equivalent Q P) : Density Q e x z ↔ Density P e x z :=
  or_congr (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => and_congr (chord_under g) (balance_under g))
    (and_congr (not_congr (exists_congr fun _ => width_under g)) (g.origin _))

theorem probes_under (g : Equivalent Q P) (h : SameProbes Q x y a b) : SameProbes P x y a b := by
  intro D z
  have lift (i j : X) : ProbeHit Q D i j ↔ ProbeHit P D i j :=
    exists_congr fun _ => and_congr Iff.rfl (g _ _)
  exact (lift x y).symm.trans ((h D ((g.dilation _).mpr z)).trans (lift a b))

theorem scan_under (g : Equivalent Q P) (e : X) : Agree (Scan Q e) (Scan P e) :=
  fun _ _ _ => exists_congr fun _ => and_congr (g.radial _ _)
    (and_congr ⟨probes_under g,probes_under g.reverse⟩ (density_under g))

theorem reread_under (g : Equivalent (KernelEdges K) (KernelEdges L))
    (r : ∀ x z, ConstantRow K x z ↔ ConstantRow L x z) : Agree (Reread K) (Reread L) :=
  fun x y z => ⟨fun h v e j => (scan_under g e x y z).mp (h v e ((r v e).mpr j)),
    fun h v e j => (scan_under g e x y z).mpr (h v e ((r v e).mp j))⟩

#print axioms join_under
#print axioms send_under
#print axioms width_under
#print axioms chord_under
#print axioms balance_under
#print axioms density_under
#print axioms probes_under
#print axioms scan_under
#print axioms reread_under
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired

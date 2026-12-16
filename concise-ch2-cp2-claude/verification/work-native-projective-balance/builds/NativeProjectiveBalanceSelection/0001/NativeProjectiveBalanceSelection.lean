import NativeProjectiveBalanceAxis

/-! One channel identifies the recovered compact datum among all stable inputs. Its next response is identical and its dual partner is unique. -/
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

theorem Fixed.stable (h : Fixed K e f o) : Stable K e f o :=
  (stable_exists h.1).mpr ⟨K,h,fun _ _ => Iff.rfl⟩

theorem Returns.stable (h : Returns K) (m : Frame K e f o) (r : ConstantRow K o e) :
    Stable K e f o :=
  (stable_exists m).mpr ⟨_,h.full m r,fun x y =>
    (h.2.1.edges x y).trans (extract_edges (Expand K) x y).symm⟩

theorem motion_stable (h : MotionData K e f o) : Stable K e f o := by
  obtain ⟨p,g,_⟩ := h.projection (L:=Dual (KernelEdges K) e true) (fun _ _ _ => Iff.rfl)
  exact (stable_exists (motion_frame h)).mpr ⟨_,fixed_datum.mpr (pencil_data_iff.mp p),g⟩

theorem Stable.shared (h : Stable K e f o) (l : Stable L g i j)
    (v : Projected K e f o A) (u : Projected L g i j A) :
    e=g ∧ o=j ∧ Equivalent (KernelEdges K) (KernelEdges L) ∧
    Agree (Walk K e f o) (Walk L g i j) := by
  have a := (fixed_iff.mp h.fixed).reproduces
  have b := (fixed_iff.mp l.fixed).reproduces
  obtain ⟨p,q,t⟩ := a.shared (a.input.sound.projected.mp
    ((h.1.same_projections h.fixed.1 h.edges).mp v)) b
    (b.input.sound.projected.mp ((l.1.same_projections l.fixed.1 l.edges).mp u))
  exact ⟨p,q,fun x y => (h.edges x y).trans ((t.edges x y).trans (l.edges x y).symm),t⟩

theorem Stable.closure (h : Stable K e f o) :
    let J := Walk K e f o
    Stable J e f o ∧ Agree J (Walk J e f o) ∧
      ∃ L, Polar.Closure J L e f o ∧ ∀ B, Polar.Closure J B e f o → Agree B L :=
  ⟨h.fixed.stable,h.fixed.2,whole_pair.mp (fixed_iff.mp h.fixed)⟩

theorem Stable.select (h : Stable K e f o) :
    Fixed K e f o ↔ Local K ∧ Column K e f o ∧ Conserves K e f o ∧ Meets K e :=
  fixed_iff.trans ⟨fun d => ⟨d.1.1.2.1,d.1.1.2.2,d.1.2,d.2⟩,
    fun ⟨a,b,c,m⟩ => ⟨⟨⟨h.1,a,b⟩,c⟩,m⟩⟩

#print axioms Fixed.stable
#print axioms Returns.stable
#print axioms motion_stable
#print axioms Stable.shared
#print axioms Stable.closure
#print axioms Stable.select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance

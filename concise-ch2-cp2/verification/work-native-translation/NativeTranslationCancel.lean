import NativeTranslationAxis
import NativeTranslationRadial

/-! Use two opposite translations in both orders. Before any group laws are known the round trips already preserve every axial reading. -/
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

structure AlongPencil (Q : X → X → Prop) (f : X) (D : X → X → Prop) : Prop
    extends RespectsPencils Q D where
  stays : ∀ {x y}, D x y → Same Q f x y

theorem AlongPencil.compose (h : AlongPencil Q f M) (g : AlongPencil Q f N) :
    AlongPencil Q f (fun x y => ∃ z, M x z ∧ N z y) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x
    obtain ⟨z,m⟩ := h.total x
    obtain ⟨y,n⟩ := g.total z
    exact ⟨y,z,m,n⟩
  · rintro _ _ _ _ _ nk t ⟨_,a,b⟩ ⟨_,c,d⟩
    exact g.keep nk (h.keep nk t a c) b d
  rintro _ _ ⟨_,a,b⟩
  exact link (h.stays a) (g.stays b)

variable (d : MotionCore Q e f o) (g₀ : Gap Q f o)
include d g₀

theorem along_fixed (h : AlongPencil Q f D) (v : D o o) : FixedRows Q o f D := by
  obtain ⟨_,m,ef,fe,_⟩ := d.exchange
  intro x y ix t
  obtain ⟨u,mx⟩ := m.left x
  obtain ⟨w,my⟩ := m.left y
  have i := image_under m fe (d.bridge_origin m) mx ix (fun _ => d.pin_origin) d.origin
  have x0 := m.flip.same ef (d.bridge_origin m.flip) mx ((d.gap_low g₀ u).mp i)
  have y0 := h.keep (d.gap_unit g₀) x0 v t
  have j := (d.gap_low g₀ w).mpr (m.same ef (d.bridge_origin m) my y0)
  obtain rfl := d.gap_unique g₀ i j (m.same fe mx my (h.stays t))
  exact m.flip.same_row mx my

theorem along_first (t : ProbeSum Q A) : AlongPencil Q f (A e) :=
  ⟨⟨t.total e,fun n s => t.compatible n ident s⟩,
    fun {x _} r => t.compatible (d.gap_high g₀) (d.gap_axis g₀) ident (t.zero d.origin x).1 r⟩

theorem along_last (t : ProbeSum Q A) (inv : A e b o) :
    AlongPencil Q f (fun x y => A x b y) :=
  ⟨⟨fun x => t.total x b,fun n s => t.compatible n s ident⟩,
    fun {x _} r => t.compatible (d.gap_high g₀) ident
      ((d.gap_low g₀ _).mp (inverse_image d g₀ t inv)) (t.zero d.origin x).2 r⟩

theorem initial_cancel (t : ProbeSum Q A) (inv : A e b o)
    (l : A x b u) (r : A y b v) (s : Same Q e u v) : Same Q e x y := by
  have c := (along_last d g₀ t inv).compose (along_first d g₀ t)
  have k := first_fixed d g₀ c.toRespectsPencils (along_fixed d g₀ c ⟨_,(t.zero d.origin b).1,inv⟩) t
  obtain ⟨_,i⟩ := t.total e u
  obtain ⟨_,j⟩ := t.total e v
  exact link (k ⟨_,l,i⟩) (link (t.compatible (d.gap_unit g₀) ident s i j) (flip (k ⟨_,r,j⟩)))

theorem accessible_radial (t : ProbeSum Q A) (inv : A e b o)
    (z : X) (i : ImagePoint Q e o z) : Radial Q e z :=
  images_radial d g₀ t (inverse_image d g₀ t inv) inv (initial_cancel d g₀ t inv) i

#print axioms AlongPencil
#print axioms AlongPencil.compose
#print axioms along_fixed
#print axioms along_first
#print axioms along_last
#print axioms initial_cancel
#print axioms accessible_radial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

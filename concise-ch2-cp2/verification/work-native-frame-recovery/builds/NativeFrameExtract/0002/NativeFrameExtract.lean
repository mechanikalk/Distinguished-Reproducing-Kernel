import NativeFrameSamples
import NativeFrameInterpolation

/-! Interpolation extracts the full pairing from any three compatible
entries. This works even for many-to-many correspondences. No choice of
cube root, representative or inverse map is made. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

variable {K : X → X → X → Prop} {S : X → X → Prop}

def Fits (Q : X → X → Prop) (e f t z w l : X) :=
  ∃ a b, Opposite Q e f t a ∧ Plus Q e f t t b ∧
    CubicProbe Q e f t z ∧ CubicProbe Q e f a w ∧ CubicProbe Q e f b l

theorem Fits.unique (h : Three Q e f i) (g : Fits Q e f s z w l)
    (k : Fits Q e f t z w l) : s=t := by
  obtain ⟨_,_,a,b,c,d,j⟩ := g
  obtain ⟨_,_,p,q,r,u,v⟩ := k
  exact cubic_interpolation h a p b q c r d u j v

namespace RealizesKernel
variable (h : RealizesKernel Q e f i K)
include h

theorem probe (g : Pairing Q e f x y t) (k : K x y z) : CubicProbe Q e f t z := by
  obtain ⟨_,p,r,pr,_⟩ := h.1.ground
  obtain ⟨_,w,pair,rest⟩ := (h.2 x y z).mp k
  obtain rfl := p.pairing_unique r pr g pair
  exact ⟨w,rest⟩

theorem fit (samp : Samples Q K x y z w l) (g : Pairing Q e f x y t) :
    Fits Q e f t z w l := by
  obtain ⟨o,a,b,ho,ha,hb,cz,cw,cl⟩ := samp
  obtain ⟨_,p,r,pr,_⟩ := h.1.ground
  obtain ⟨_,pa⟩ := p.pairing_exists r pr a y
  obtain ⟨_,pb⟩ := p.pairing_exists r pr b y
  have po := h.1.hermitian (pair_zero h.1 ho y) (h.1.real_conj (h.1.real_zero ho))
  exact ⟨_,_,⟨o,ho,p.gram_add r pr h.1.no_box ((intrinsic_sum h.1 _ _ _).mpr ha) g pa po⟩,
    p.gram_add r pr h.1.no_box ((intrinsic_sum h.1 _ _ _).mpr hb) g g pb,
    h.probe g cz,h.probe pa cw,h.probe pb cl⟩

theorem extract (samp : Samples Q K x y z w l) (t : X) :
    Fits Q e f t z w l ↔ Pairing Q e f x y t := by
  refine ⟨fun fit => ?_,h.fit samp⟩
  obtain ⟨_,p,r,pr,_⟩ := h.1.ground
  obtain ⟨_,g⟩ := p.pairing_exists r pr x y
  exact Fits.unique h.1 (h.fit samp g) fit ▸ g

theorem symmetry (total : ∀ x, ∃ y, S x y) (onto : ∀ y, ∃ x, S x y) :
    KeepsLabels K S ↔ KeepsLabels (Pairing Q e f) S := by
  refine ⟨?_,h.of_pair⟩
  intro c x y u v sx sy t
  obtain ⟨_,_,_,samp⟩ := samples_exist h x y
  have other := (h.correspondence total onto c).samples c sx sy samp
  exact (h.extract samp t).symm.trans (h.extract other t)

/-- Surjectivity is enough. No injectivity or marked-point constraint. -/
theorem fixed {g : X → X} (onto : ∀ y, ∃ x, g x=y) :
    KernelFixed K g ↔ KernelFixed (Pairing Q e f) g := by
  have eq (T : X → X → X → Prop) :
      KernelFixed T g ↔ KeepsLabels T (fun x y => g x=y) :=
    ⟨fun d {_ _ _ _} a b => a ▸ b ▸ d _ _,fun d _ _ => d rfl rfl⟩
  exact (eq _).trans ((h.symmetry (fun _ => ⟨_,rfl⟩) onto).trans (eq _).symm)

theorem actions (S : X → X → Prop) : TableAction K S ↔ PairAction Q e f S :=
  ⟨fun a => ⟨a.total,a.onto,fun x y => a.respects ((h.rows _ _).mpr x) ((h.rows _ _).mpr y),
    (h.symmetry a.total a.onto).mp a.compares⟩,h.action⟩

theorem selected (S : X → X → Prop) : TableSelected K S ↔ SelectedMotion Q e f S := by
  constructor
  · rintro ⟨a,inv,p⟩
    exact ⟨⟨(h.actions _).mp a,fun T d => inv T ((h.actions _).mpr d)⟩,(h.period _).mp p⟩
  · rintro ⟨⟨a,inv⟩,p⟩
    exact ⟨(h.actions _).mpr a,fun T d => inv T ((h.actions _).mp d),(h.period _).mpr p⟩

theorem phases :
    ∃ j, Opposite Q e f i j ∧ i≠j ∧
      TableSelected K (PhaseTurn Q e f i) ∧ TableSelected K (PhaseTurn Q e f j) ∧
      (¬ PhaseTurn Q e f j e i) ∧
      (∀ x y, PhaseTurn Q e f j x y ↔ PhaseTurn Q e f i y x) ∧
      ∀ S, TableSelected K S ↔ PresentsPhase Q e f i S ∨ PresentsPhase Q e f j S := by
  obtain ⟨j,opp,ne,a,b,d,inv,all⟩ := two_phases h.1
  exact ⟨j,opp,ne,(h.selected _).mpr a,(h.selected _).mpr b,d,inv,
    fun S => (h.selected _).trans (all S)⟩

#print axioms extract
#print axioms symmetry
#print axioms fixed
#print axioms actions
#print axioms selected
#print axioms phases
end RealizesKernel
end Concise.NativeIncidenceDiagram.LocalBook.Profile

import NativeCodePlaneMetric
import NativeCodeForm
import NativeCodeEnum

/-! Finite tests, including tolerance tests, now agree without an
inclusion of the tables of infinite profiles. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y}

variable {C : Nat → GaussianCode} {U : Nat → X} {V : Nat → Y}

def Realizes (Q : X → X → Prop) (e f i : X) (C : Nat → GaussianCode) (U : Nat → X) :=
  ∀ n, PointEncoded Q e f i (C n) (U n)

def Fast (Q : X → X → Prop) (e f : X) (C : Nat → GaussianCode) :=
  ∀ n r s, PointNatLE Q e f n r → PointNatLE Q e f n s → PointNear Q e f (C r) (C s) n

theorem realization_iff (h : Three Q e f i) :
    Uniform Q e f i ↔ ∃ U, Realizes Q e f i readCode U :=
  uniform_iff_sequence (encode h)

theorem uniform_streams (h : Three Q e f i) (u : Uniform Q e f i) (C : Nat → GaussianCode) :
    ∃ U, Realizes Q e f i C U := u C (fun n => encode h (C n))

variable (h : Three Q e f i) (k : Three R a b c)
include h k

theorem Common.encoded (g : Common Q e f i R a b c x p) (z : GaussianCode) :
    PointEncoded Q e f i z x ↔ PointEncoded R a b c z p := by
  obtain ⟨y,hy⟩ := encode h z
  obtain ⟨q,hq⟩ := encode k z
  have both : Common Q e f i R a b c y q :=
    ⟨Form.ofCode z,(Form.at_code h).mpr hy,(Form.at_code k).mpr hq⟩
  exact ⟨fun dx => (g.eq both h k).mp (h.code_unique dx hy) ▸ hq,
    fun dp => (g.eq both h k).mpr (k.code_unique dp hq) ▸ hy⟩

theorem common_iff_code :
    Common Q e f i R a b c x p ↔ ∃ z, PointEncoded Q e f i z x ∧ PointEncoded R a b c z p := by
  constructor
  · intro g
    obtain ⟨z,hz⟩ := complete_code h (g.drawn h)
    exact ⟨z,hz,(g.encoded h k z).mp hz⟩
  · rintro ⟨z,dx,dp⟩
    exact ⟨_,(Form.at_code h).mpr dx,(Form.at_code k).mpr dp⟩

theorem near_iff (z w : GaussianCode) (n : Nat) :
    PointNear Q e f z w n ↔ PointNear R a b z w n := int_less_iff h k _ _

theorem fast_iff : Fast Q e f C ↔ Fast R a b C :=
  ⟨fun g n r s u v => (near_iff h k _ _ _).mp
    (g n r s ((nat_le_iff h k n r).mpr u) ((nat_le_iff h k n s).mpr v)),
   fun g n r s u v => (near_iff h k _ _ _).mpr
    (g n r s ((nat_le_iff h k n r).mp u) ((nat_le_iff h k n s).mp v))⟩

theorem rapid_iff (g : ∀ n, Common Q e f i R a b c (U n) (V n)) :
    PointRapid Q e f i U ↔ PointRapid R a b c V := by
  constructor
  · rintro ⟨C,dx,fast⟩
    exact ⟨C,fun n => ((g n).encoded h k _).mp (dx n),(fast_iff h k).mp fast⟩
  · rintro ⟨C,dp,fast⟩
    exact ⟨C,fun n => ((g n).encoded h k _).mpr (dp n),(fast_iff h k).mpr fast⟩

theorem stream_iff (hv : Realizes R a b c C V) :
    (∃ U, Realizes Q e f i C U) ↔ ∃ U : Nat → X, ∀ n, Common Q e f i R a b c (U n) (V n) :=
  ⟨fun ⟨U,hu⟩ => ⟨U,fun n => (common_iff_code h k).mpr ⟨_,hu n,hv n⟩⟩,
   fun ⟨U,g⟩ => ⟨U,fun n => ((g n).encoded h k _).mpr (hv n)⟩⟩

theorem common_limit (uni : Uniform Q e f i) (fast : PointRapid R a b c V) :
    ∃ U x, PointRapidTo Q e f i U x ∧ ∀ n, Common Q e f i R a b c (U n) (V n) := by
  obtain ⟨C,enc,_⟩ := id fast
  obtain ⟨U,g⟩ := (stream_iff h k (C:=C) (V:=V) enc).mp (uniform_streams h uni C)
  have quick := (rapid_iff h k g).mpr fast
  obtain ⟨x,tend⟩ := h.point.limits.finish quick
  exact ⟨U,x,⟨quick,tend⟩,g⟩

#print axioms common_iff_code
#print axioms rapid_iff
#print axioms common_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile

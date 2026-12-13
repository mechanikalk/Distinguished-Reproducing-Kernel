import NativeFramePairing

/-! Relabellings fixing the first mark can move the auxiliary mark.
All axis tests still transport, and the image of the imaginary mark
determines the action on the entire scalar line. -/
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

variable {Y : Type} {R : Y → Y → Prop}

theorem auxiliary_image (p : Relabel Q R) (e f : X) :
    Auxiliary Q e f ↔ Auxiliary R (p.send e) (p.send f) :=
  and_congr (p.normal e f) (map_exists p fun k =>
    and_congr (p.corner e f k) (p.same k f e))

namespace ScalarAgreement

variable (a : ScalarAgreement Q e f g)
include a

theorem expression (i : X) (t : GaussianTerm) (x : X) :
    t.Draw Q e f i x ↔ t.Draw Q e g i x := by
  induction t generalizing x with
  | zero | one | imag => exact Iff.rfl
  | neg _ ih => exact exists_congr (fun b => and_congr (ih b) (a.opposite b x))
  | inv _ ih => exact exists_congr (fun b => and_congr (ih b) (a.inverse b x))
  | add _ _ ih jh => exact exists_congr (fun b => and_congr (ih b) (exists_congr
      (fun c => and_congr (jh c) (a.plus b c x))))
  | mul _ _ ih jh => exact exists_congr (fun b => and_congr (ih b) (exists_congr
      (fun c => and_congr (jh c) (a.times b c x))))

theorem window (i x : X) (t s : GaussianTerm) : Window Q e f i x t s ↔ Window Q e g i x t s :=
  exists_congr fun u => and_congr (a.expression i t u) (or_congr Iff.rfl
    (exists_congr fun d => exists_congr fun b => exists_congr fun w =>
      exists_congr fun c => exists_congr fun v => and_congr (a.difference u x d)
        (and_congr (a.norm d b) (and_congr (a.norm w c)
          (and_congr (a.plus b c v) (a.expression i s v))))))

theorem answers (i x : X) : SameTests Q e f i x Q e g i x :=
  ⟨Iff.rfl,a.window i x,fun t s => exists_congr fun y =>
    and_congr Iff.rfl (and_congr Iff.rfl (a.window i y t s))⟩

end ScalarAgreement

variable (h : Three Q e f i) {p d : Relabel Q Q}
include h

theorem moved_frame (pe : p.send e=e) : FrameAgreement Q e f (p.send f) := by
  have a := (auxiliary_image p e f).mp (base_auxiliary h)
  rw [pe] at a
  exact auxiliary_agreement h a

theorem moved_axis (pe : p.send e=e) (x : X) :
    SameTests Q e f i x Q e f (p.send i) (p.send x) := by
  have m := tests_map p e f i x
  rw [pe] at m
  exact m.trans ((moved_frame h pe).symm.toScalarAgreement.answers _ _)

theorem moved_roots (pe : p.send e=e) :
    Three Q e f (p.send i) ∧ (p.send i=i ∨ Opposite Q e f i (p.send i)) := by
  obtain ⟨j,m,_,opp,_,minus,roots,marks⟩ := h.orientations
  have a := moved_frame h pe
  have om := (p.opposite e f e m).mp minus
  have sq := (p.times e f i i m).mp ((roots i).mpr (.inl rfl))
  rw [pe] at om sq
  have min := (a.opposite _ _).mpr om
  have eq : p.send m=m := term_single h (t:=.neg .one) ⟨e,rfl,min⟩ ⟨e,rfl,minus⟩
  rw [eq] at sq
  have pair := (roots _).mp ((a.times _ _ _).mpr sq)
  exact ⟨(marks _).mpr pair,pair.imp_right (fun s => s.symm ▸ opp)⟩

theorem axis_unique (pe : p.send e=e) (de : d.send e=e) (agree : p.send i=d.send i)
    (rx : Radial Q e x) : p.send x=d.send x := by
  have m := moved_axis h de x
  rw [← agree] at m
  have rp : Radial Q e (p.send x) := pe ▸ (p.radial e x).mp rx
  have rd : Radial Q e (d.send x) := de ▸ (d.radial e x).mp rx
  exact (axis_tests (moved_roots h pe).1 rp rd).mp ((moved_axis h pe x).symm.trans m)

theorem axis_fixed (pe : p.send e=e) (pi : p.send i=i)
    (rx : Radial Q e x) : p.send x=x :=
  axis_unique (d:=identityRelabel Q) h pe rfl pi rx

theorem axis_star (pe : p.send e=e) (move : p.send i ≠ i)
    (rx : Radial Q e x) : Conjugate Q e f x (p.send x) := by
  obtain ⟨_,r,re,_,opp,test,_⟩ := two_actions h
  obtain ⟨_,q,ref,_,_⟩ := h.ground
  obtain ⟨v,c⟩ := q.conjugate_exists ref rx
  have eq : p.send i=r.send i := term_single h (t:=.neg .imag)
    ⟨i,rfl,(moved_roots h pe).2.resolve_left move⟩ ⟨i,rfl,opp⟩
  exact ((axis_unique h pe re eq rx).trans (test x v c)).symm ▸ c

theorem axis_dichotomy (pe : p.send e=e) :
    (p.send i=i ∧ ∀ x, Radial Q e x → p.send x=x) ∨
    (p.send i≠i ∧ ∀ x, Radial Q e x → Conjugate Q e f x (p.send x)) := by
  rcases (moved_roots h pe).2 with eq|opp
  · exact .inl ⟨eq,fun _ => axis_fixed h pe eq⟩
  · have ne := (h.opposite_distinct opp).symm
    exact .inr ⟨ne,fun _ => axis_star h pe ne⟩

#print axioms moved_frame
#print axioms moved_roots
#print axioms axis_unique
#print axioms axis_dichotomy
end Concise.NativeIncidenceDiagram.LocalBook.Profile

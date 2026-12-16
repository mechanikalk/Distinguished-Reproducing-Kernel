import NativeSeedFixed
import NativeSeedOrbits
import NativeSeedCubeCompare

/-! Compare the pointwise fixed-table test with the previous compact
certificate. Limit data are now isolated from the projective proofs.
The sign follows from the diagonal at the recovered unit. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Projective (Mark exponent)
variable {K : X → X → X → Prop}

/-- The limit clause is separate, since it uses indexed streams. -/
def Completed (K : X → X → X → Prop) :=
  Closed K ∧ Populated K ∧ ∀ o e, ConstantRow K o e →
    ∃ f i, Geometric (TableEdges K) e f i ∧ Limits (TableEdges K) e f i

theorem complete_of_dual (h : Three Q e f i) (b : Bool) (a : Agree K (Dual Q e b)) :
    Completed K ∧ (Pole K ↔ b=false) := by
  have p := panel_of_three h
  have d : Equivalent Q (TableEdges K) :=
    fun x y => (p.table_edges b x y).trans (a.table x y).symm
  have j := transfer_three h d
  have gen : Generated K := ⟨_,e,f,i,b,geometric_iff.mpr p,a⟩
  have cc := fixed_iff.mp gen
  refine ⟨⟨cc.1,cc.2,?_⟩,a.pole.trans (p.table_sign (p.clean_unit (no_return h)) b)⟩
  intro o u row
  have eq := ((p.dual_constant b o u).mp ((a.row o u).mp row)).2
  exact ⟨f,i,eq.symm ▸ geometric_limits.mpr j⟩

theorem complete_output (c : Completed K) :
    ∃ e f i b, Three (TableEdges K) e f i ∧ Recognized K e f i ∧
      (Pole K ↔ b=false) ∧ Agree K (Dual (TableEdges K) e b) := by
  obtain ⟨cl,⟨x,y,z,hit⟩,limits'⟩ := c
  obtain ⟨o,e,b,row,ok,_⟩ := (cl.fixed x y z).mp hit
  obtain ⟨f,i,g⟩ := limits' o e row
  have j := geometric_limits.mp g
  have p := panel_of_three j
  have a := cl.replay row p b ok
  exact ⟨e,f,i,b,j,recognize p a,ok.1 (p.clean_unit (no_return j)),a⟩

theorem completed_iff : Completed K ↔ ∃ Q e f i b, Three Q e f i ∧ Agree K (Dual Q e b) := by
  constructor
  · intro c
    obtain ⟨_,_,_,_,j,_,_,a⟩ := complete_output c
    exact ⟨_,_,_,_,_,j,a⟩
  · rintro ⟨_,_,_,_,_,j,a⟩
    exact (complete_of_dual j _ a).1

theorem compact_iff : Observation.ReproducesKernel K ↔ Completed K ∧ ¬ Pole K := by
  constructor
  · intro cert
    obtain ⟨Q,e,f,i,h,k⟩ := Observation.recognize_kernel.mp cert
    have p := panel_of_three h
    have a : Agree K (Dual Q e true) :=
      fun x y z => (k x y z).trans (p.dual_iff true x y z).symm
    obtain ⟨c,tag⟩ := complete_of_dual h true a
    exact ⟨c,fun pole => Bool.noConfusion (tag.mp pole)⟩
  · rintro ⟨c,clean⟩
    obtain ⟨e,f,i,b,h,_,tag,a⟩ := complete_output c
    cases b
    · exact False.elim (clean (tag.mpr rfl))
    · exact Observation.recognize_kernel.mpr ⟨_,e,f,i,h,fun x y z =>
        (a x y z).trans ((panel_of_three h).dual_iff true x y z)⟩

theorem reciprocal_iff :
    (∃ Q e f i, Three Q e f i ∧ Agree K (KernelGraph Q e f false)) ↔ Completed K ∧ Pole K := by
  constructor
  · rintro ⟨Q,e,f,i,h,k⟩
    have a : Agree K (Dual Q e false) :=
      fun x y z => (k x y z).trans ((panel_of_three h).dual_iff false x y z).symm
    obtain ⟨c,tag⟩ := complete_of_dual h false a
    exact ⟨c,tag.mpr rfl⟩
  · rintro ⟨c,pole⟩
    obtain ⟨e,f,i,b,h,_,tag,a⟩ := complete_output c
    obtain rfl := tag.mp pole
    exact ⟨_,e,f,i,h,fun x y z => (a x y z).trans ((panel_of_three h).dual_iff false x y z)⟩

theorem read_both (c : Completed K) :
    ∃ e f i, Three (TableEdges K) e f i ∧ Recognized K e f i ∧ Recovery (TableEdges K) e f ∧
    Clear (TableEdges K) e ∧ (∀ a x, Radial (TableEdges K) e a → Mark (TableEdges K) e x →
        AxisValue (TableEdges K) e (exponent (TableEdges K) e a x)) ∧
    ∀ s, Completed (Dual (TableEdges K) e s) ∧ (Pole (Dual (TableEdges K) e s) ↔ s=false) := by
  obtain ⟨e,f,i,_,j,r,_⟩ := complete_output c
  have p := panel_of_three j
  have clean : NoReturn (TableEdges K) e := no_return j
  exact ⟨e,f,i,j,r,p.recover,p.clear_iff.mpr clean,p.return_iff_values.mp clean,
    fun s => complete_of_dual j s (fun _ _ _ => Iff.rfl)⟩

#print axioms completed_iff
#print axioms compact_iff
#print axioms reciprocal_iff
#print axioms read_both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed

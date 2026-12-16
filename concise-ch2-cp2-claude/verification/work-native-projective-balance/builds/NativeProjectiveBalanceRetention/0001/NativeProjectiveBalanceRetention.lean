import NativeProjectiveBalanceFilter
import NativeProjectiveBalanceRecover

/-! The two distinguished labels retain the readings and the whole
reread table. Balance additionally needs the value at the marked
diagonal. For the restriction itself to be a datum it must keep every
label actually used. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
open Seed Generation
variable {X : Type} {K A : X → X → X → Prop} {B : X → Prop}
variable {e f o : X}

variable (d : Datum K e f o)
include d

theorem filter_input (ho : B o) (he : B e) : Input (Filtered K B) e f o := by
  have frame := filter_frame d ho he
  refine ⟨frame,fun x y z k => (frame.reply x y z).mpr ?_⟩
  exact (scan_under (filter_edges d ho he) e x y z).mp ((datum_sound d).value x y z k.1)

theorem filter_input_iff (B : X → Prop) : Input (Filtered K B) e f o ↔ B o ∧ B e :=
  ⟨fun h => (filter_frame_iff d B).mp h.1,fun h => filter_input d h.1 h.2⟩

theorem filter_local (ho : B o) (he : B e) : Local (Filtered K B) := by
  apply (local_iff (filter_frame d ho he).spine).mpr
  intro x y u v same z
  exact and_congr ((pencil_data_iff.mpr d).2.1 x y u v
    (probes_under (filter_edges d ho he).reverse same) z) Iff.rfl

theorem filter_balanced_iff (ho : B o) (he : B e) :
    Balanced (Filtered K B) e f o ↔ ∃ z, K e e z ∧ B z :=
  ⟨fun h => (balanced_iff.mp h).2.2,
    fun k => balanced_iff.mpr ⟨filter_input d ho he,filter_local d ho he,k⟩⟩

theorem filter_projected (ho : B o) (he : B e) :
    Projected K e f o A ↔ Projected (Filtered K B) e f o A := by
  obtain ⟨q,s⟩ := read_change (filter_edges d ho he) (filter_rows d he)
  apply (datum_sound d).projected.trans
  apply Iff.trans _ (filter_input d ho he).sound.projected.symm
  exact ⟨fun h => h.imp (fun v x y z => (v x y z).trans (q x y z))
    (fun v x y z => (v x y z).trans (s x y z)),
    fun h => h.imp (fun v x y z => (v x y z).trans (q x y z).symm)
      (fun v x y z => (v x y z).trans (s x y z).symm)⟩

theorem filter_reread (ho : B o) (he : B e) : Agree K (Reread (Filtered K B)) :=
  fun x y z => (datum_fixed d x y z).trans
    (reread_under (filter_edges d ho he) (filter_rows d he) x y z)

theorem filter_datum_iff (B : X → Prop) :
    Datum (Filtered K B) e f o ↔ ∀ x y z, K x y z → B z := by
  constructor
  · intro h x y z k
    obtain ⟨ho,he⟩ := (filter_frame_iff d B).mp (datum_frame h)
    exact ((datum_fixed h x y z).mpr ((filter_reread d ho he x y z).mp k)).2
  · intro keep
    obtain ⟨x,_,hit⟩ := (datum_frame d).meeting
    obtain ⟨z,w,k,row⟩ := id hit
    obtain ⟨rfl,rfl⟩ := (datum_sound d).constant w row
    have ho := keep _ _ _ k
    have he := keep _ _ _ (row x)
    refine fixed_iff.mpr ⟨(filter_input d ho he).sound.1,fun u v t => ?_⟩
    exact Iff.trans ⟨fun h => h.1,fun h => ⟨h,keep u v t h⟩⟩ (filter_reread d ho he u v t)

#print axioms filter_input
#print axioms filter_input_iff
#print axioms filter_local
#print axioms filter_balanced_iff
#print axioms filter_projected
#print axioms filter_reread
#print axioms filter_datum_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance

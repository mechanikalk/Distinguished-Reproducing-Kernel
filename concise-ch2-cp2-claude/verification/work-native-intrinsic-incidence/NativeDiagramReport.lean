import NativeUnmarkedReport
import NativeDiagramInvariance

/-! The extra bit reads an event found inside the relation. No mark,
motion, candidate dimension or scalar is a parameter of the test. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram
open NativeIncidenceClaims (fullBits incident)
open NativeDirectUpdate (Fixed)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {b : Nat → Bool}

def Observed (Q : X → X → Prop) (e f : X) :=
  ∃ x y, Turn Q e f e x ∧ Turn Q e f x y ∧ Q y e ∧ Normal Q x e

def Witness (Q : X → X → Prop) := ∃ e f, Frame Q e f ∧ Observed Q e f

def Report (Q : X → X → Prop) (b : Nat → Bool) :=
  Fixed b ∧ ReadsShape Q b ∧ (b incident=true ↔ Witness Q)

theorem observed_iff {e f : X} {g : X → X} (hp : Presents Q e f g) :
    Observed Q e f ↔ Contact Q g e := by
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    obtain rfl := (hp.2 _ _).mp hx
    obtain rfl := (hp.2 _ _).mp hy
    exact h
  · exact fun h => ⟨_,_,(hp.2 _ _).mpr rfl,(hp.2 _ _).mpr rfl,h⟩

theorem Relabel.observed (r : Relabel Q R) (e f : X) :
    Observed Q e f ↔ Observed R (r.send e) (r.send f) := by
  constructor
  · rintro ⟨x,y,h,k,l,n⟩
    exact ⟨_,_,(r.turn _ _ _ _).mp h,(r.turn _ _ _ _).mp k,
      (r.respects _ _).mp l,(r.normal _ _).mp n⟩
  · rintro ⟨x,y,h,k,l,n⟩
    obtain ⟨a,rfl⟩ := r.onto x
    obtain ⟨c,rfl⟩ := r.onto y
    exact ⟨_,_,(r.turn _ _ _ _).mpr h,(r.turn _ _ _ _).mpr k,
      (r.respects _ _).mpr l,(r.normal _ _).mpr n⟩

theorem Relabel.witness (r : Relabel Q R) : Witness Q ↔ Witness R := by
  constructor
  · rintro ⟨e,f,h,k⟩
    exact ⟨_,_,(r.frame _ _).mp h,(r.observed _ _).mp k⟩
  · rintro ⟨e,f,h,k⟩
    obtain ⟨a,rfl⟩ := r.onto e
    obtain ⟨c,rfl⟩ := r.onto f
    exact ⟨_,_,(r.frame _ _).mpr h,(r.observed _ _).mpr k⟩

theorem Relabel.reads (r : Relabel Q R) : ReadsShape Q b ↔ ReadsShape R b := by
  have h := imp_congr r.edge r.fork
  exact ⟨fun a => ⟨a.1.trans r.edge,a.2.1.trans h,a.2.2.trans (not_congr r.box)⟩,
    fun a => ⟨a.1.trans r.edge.symm,a.2.1.trans h.symm,a.2.2.trans (not_congr r.box.symm)⟩⟩

theorem Relabel.report (r : Relabel Q R) : Report Q b ↔ Report R b :=
  ⟨fun a => ⟨a.1,r.reads.mp a.2.1,a.2.2.trans r.witness⟩,
    fun a => ⟨a.1,r.reads.mpr a.2.1,a.2.2.trans r.witness.symm⟩⟩

theorem complete_of_witness (hw : Witness Q) :
    Report Q b ↔ Plane Q ∧ ∀ i, b i=fullBits i := by
  constructor
  · exact fun h => ⟨plane_of_report h.1 h.2.1,
      complete_at_incidence h.1 h.2.1 (h.2.2.mpr hw)⟩
  · rintro ⟨hp,ha⟩
    exact ⟨NativeFiveReadings.transfer ha NativeConstructiveSelection.exists_full.1,
      ⟨⟨fun _ => fork_edge hp.1,fun _ => ha 11⟩,
       ⟨fun _ _ => hp.1,fun _ => ha 12⟩,
       ⟨fun _ => hp.2,fun _ => ha 15⟩⟩,
      ⟨fun _ => hw,fun _ => ha 3⟩⟩

theorem full_report : Report Q fullBits ↔ Plane Q ∧ Witness Q :=
  ⟨fun h => ⟨plane_of_report h.1 h.2.1,h.2.2.mp rfl⟩,
   fun h => (complete_of_witness h.2).mpr ⟨h.1,fun _ => rfl⟩⟩

/-- A common column has the right shape, even though no observed
frame exists. Thus the chart hypothesis in the realization matters. -/
def column (_ y : Bool) := y=false

theorem outside_chart : Plane column ∧ ¬ Witness column ∧
    Report column NativeIndependentChecks.withoutC := by
  have hp : Plane column := by
    refine ⟨⟨true,false,false,by decide,rfl,rfl⟩,?_⟩
    rintro ⟨_,_,_,_,_,hn,h,_,g,_⟩
    exact hn (Eq.trans h (Eq.symm g))
  have hn : ¬ Witness column := by
    rintro ⟨e,f,⟨_,⟨y,hy,hf⟩,h⟩,_⟩
    have he : f=y := hy.1.resolve_right (fun p => p ⟨false,rfl,rfl⟩)
    exact h e (.inl rfl) (he.trans hf)
  have hc := partial_report hp
  exact ⟨hp,hn,hc.1,hc.2.1,⟨fun h => Bool.noConfusion h,fun h => False.elim (hn h)⟩⟩

#print axioms Relabel.report
#print axioms full_report
#print axioms outside_chart
end Concise.NativeIncidenceDiagram

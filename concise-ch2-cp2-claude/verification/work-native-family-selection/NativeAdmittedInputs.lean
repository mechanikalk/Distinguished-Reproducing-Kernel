import NativeJointObservation

/-! Recover both input domains from actual variable-dimensional compact
chart transitions. Only the chart event, unit anchor and trace condition
enter CompactEvent. The signed kernels, direction and phase are computed
from this witness. Arbitrary indexed finite rows are evaluated using its
carried kernel. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeAdmittedInputs
open NativeCompletedScalarAlgebra (Scalar)
open NativeCompletedPointGeometry (Point origin)
open NativeCompletedDatumBridge (scalarOps)
open NativeSelection (Vec ChartKernel Domain Event Selected overlap generatorTrace
  point vector point_vector phase phase_unique point_generator overlap_pairing)
open NativeJointSigned (NState NKernel Input direction partner)
open NativeJointGenericSentence (Admitted Generated rowsSection)
open NativeCompletedQuadrance (fromCompact fromCompact_canonical)
variable {m : Nat} {I : Type} {face : Bool}

/-- The two endpoints are admitted in the same domain, with the whole
ordered transition under its actual kernel and successor. -/
structure CompactEvent (m : Nat) where
  u : Vec m
  v : Vec m
  unit : overlap u u=1
  trace : generatorTrace u v=0
  State : Type
  K : State → ChartKernel true m
  extra : State → Prop
  next : State → State
  D : Domain true u v K extra next
  source : State
  target : State
  before : D.admitted source
  after : D.admitted target
  step : Event true u v K next source target

theorem selected (w : CompactEvent m) : Selected true w.u w.v :=
  ⟨w.unit,w.trace,w.State,w.K,w.extra,w.next,w.D,w.source,w.before⟩

theorem dimension (w : CompactEvent m) : m=2 :=
  NativeSelection.dimension_of_selected (selected w)

theorem both_faces (w : CompactEvent m) : NativeSelection.Joint w.u w.v :=
  NativeSelection.selected_other (selected w)

theorem event_of_selected {u v : Vec m} (h : Selected true u v) :
    ∃ w : CompactEvent m, w.u=u ∧ w.v=v := by
  obtain ⟨hu,ht,S,K,extra,next,D,t,htarget⟩ := h
  obtain ⟨s,hsource,hstep⟩ := D.prior t htarget
  exact ⟨⟨u,v,hu,ht,S,K,extra,next,D,s,t,hsource,htarget,hstep⟩,rfl,rfl⟩

/-- The transport uses the dimension theorem, with no dimension hypothesis. -/
def toTwo (w : CompactEvent m) : CompactEvent 2 := dimension w ▸ w

def signed (w : CompactEvent m) : Bool → NKernel :=
  let e := toTwo w
  fromCompact (e.K e.source)

theorem signed_eq (w : CompactEvent m) : signed w=NativeJointSigned.canonical := by
  let e := toTwo w
  change fromCompact (e.K e.source)=_
  rw [(e.D.carries e.source e.before).1,fromCompact_canonical]

theorem same_returned_kernel (w : CompactEvent m) :
    fromCompact ((toTwo w).K (toTwo w).target)=signed w := by
  let e := toTwo w
  rw [signed_eq]
  change fromCompact (e.K e.target)=_
  rw [(e.D.carries e.target e.after).1,fromCompact_canonical]

theorem phase_from_action (w : CompactEvent m) :
    let e := toTwo w
    NativeSelection.Identifies e.u e.v (phase e.u e.v) ∧
      ∀ d, NativeSelection.Identifies e.u e.v d → d=phase e.u e.v :=
  ⟨NativeSelection.recovered_identifies (selected (toTwo w)),
    fun _ hd => phase_unique (toTwo w).unit hd⟩

abbrev Contents (I : Type) := I → Point → Scalar
abbrev Rows (I : Type) := I → List (Scalar × Point)

def emit (w : CompactEvent m) (sign : Bool) (contents : Contents I) : NState I :=
  let e := toTwo w
  (signed w sign,phase e.u e.v,point e.u,contents)

theorem emit_admitted (w : CompactEvent m) (sign : Bool) (contents : Contents I) :
    Admitted scalarOps sign (emit w sign contents) :=
  ⟨congrFun (signed_eq w) sign,(phase_from_action w).1.1,
    (overlap_pairing _ _).symm.trans (toTwo w).unit⟩

theorem input_phase (x : Input face I) :
    phase (vector (direction x)) (vector (partner x))=NativeJointSigned.phase x := by
  symm
  apply phase_unique ((NativeSelectedEvents.input_joint x) true).1
  refine ⟨NativeJointSigned.phase_unit x,?_⟩
  intro z
  rw [point_generator,point_vector,point_vector]
  rfl

/-- The old admission predicate imposes no restriction on section contents.
A frame with singleton rows is used only to obtain a chart witness. -/
theorem recover_event (s : NState I) (h : Admitted scalarOps face s) :
    ∃ w : CompactEvent 2, emit w face s.2.2.2=s := by
  let x : Input face I := NativeJointSigned.frameInput face s.2.1 h.2.1
    s.2.2.1 h.2.2 (fun _ => origin)
  obtain ⟨w,hu,hv⟩ := event_of_selected ((NativeSelectedEvents.input_joint x) true)
  refine ⟨w,?_⟩
  change (signed w face,phase w.u w.v,point w.u,s.2.2.2)=s
  rw [signed_eq,hu,hv,input_phase x,point_vector]
  exact Prod.ext h.1.symm rfl

def Reaches (m : Nat) (sign : Bool) (s : NState I) : Prop :=
  ∃ w : CompactEvent m, emit w sign s.2.2.2=s

theorem reaches_iff (m : Nat) (sign : Bool) (s : NState I) :
    Reaches m sign s ↔ m=2 ∧ Admitted scalarOps sign s := by
  constructor
  · rintro ⟨w,he⟩
    exact ⟨dimension w,he ▸ emit_admitted w sign s.2.2.2⟩
  · rintro ⟨rfl,h⟩
    exact recover_event s h

theorem admitted_iff (sign : Bool) (s : NState I) :
    (∃ m, Reaches m sign s) ↔ Admitted scalarOps sign s :=
  ⟨fun ⟨m,h⟩ => ((reaches_iff m sign s).mp h).2,
    fun h => ⟨2,recover_event s h⟩⟩

/-- The expansion uses the actual output of signed, with no restriction
on the number of terms, their coefficients or their centers. -/
def expand (k : NKernel) (r : Rows I) : Contents I :=
  fun i z => (r i).foldr (fun row acc => row.1*k z row.2+acc) 0

def assemble (w : CompactEvent m) (sign : Bool) (r : Rows I) : NState I :=
  emit w sign (expand (signed w sign) r)

theorem expand_eq (w : CompactEvent m) (sign : Bool) (r : Rows I) (i : I) :
    expand (signed w sign) r i=rowsSection (Index := I) scalarOps sign (r i) := by
  rw [signed_eq]
  rfl

def input (w : CompactEvent m) (sign : Bool) (r : Rows I) : Input sign I :=
  ⟨assemble w sign r,fun i => ⟨r i,expand_eq w sign r i⟩,emit_admitted w sign _⟩

theorem input_surjective (x : Input face I) :
    ∃ (w : CompactEvent 2) (r : Rows I), input w face r=x := by
  obtain ⟨w,he⟩ := recover_event x.val x.property.2
  let r : Rows I := fun i => Classical.choose (x.property.1 i)
  have h : expand (signed w face) r=x.val.2.2.2 := by
    funext i
    exact (expand_eq w face r i).trans (Classical.choose_spec (x.property.1 i)).symm
  refine ⟨w,r,Subtype.ext ?_⟩
  change emit w face (expand (signed w face) r)=x.val
  rw [h]
  exact he

def Assembles (m : Nat) (sign : Bool) (s : NState I) : Prop :=
  ∃ (w : CompactEvent m) (r : Rows I), assemble w sign r=s

theorem assembles_iff (m : Nat) (sign : Bool) (s : NState I) :
    Assembles m sign s ↔ m=2 ∧ Generated scalarOps sign s ∧ Admitted scalarOps sign s := by
  constructor
  · rintro ⟨w,r,rfl⟩
    exact ⟨dimension w,(input w sign r).property⟩
  · rintro ⟨rfl,h⟩
    obtain ⟨w,r,he⟩ := input_surjective (⟨s,h⟩ : Input sign I)
    exact ⟨w,r,congrArg Subtype.val he⟩

theorem input_iff (sign : Bool) (s : NState I) :
    (∃ m, Assembles m sign s) ↔ Generated scalarOps sign s ∧ Admitted scalarOps sign s :=
  ⟨fun ⟨m,h⟩ => ((assembles_iff m sign s).mp h).2,
    fun h => ⟨2,(assembles_iff 2 sign s).mpr ⟨rfl,h⟩⟩⟩

end Concise.NativeAdmittedInputs

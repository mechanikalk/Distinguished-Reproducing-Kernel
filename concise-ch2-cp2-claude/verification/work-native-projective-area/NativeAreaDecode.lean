import NativeAreaMeasure

/-! Compute the signed area ratio on the contacts of a single reading.
The auxiliary point is quantified over all admissible choices. From the
result, each of the two readings recovers arithmetic and reproduces the
same signed ratio, with the sign read from the table itself. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
open Seed Direction Generation
variable {X : Type} {Q : X → X → Prop} {e f i : X}
variable {A K : X → X → X → Prop} {b : Bool}

def FromMetric (A : X → X → X → Prop) (b : Bool) (x y z : X) :=
  ∃ a g, Flow.UnitMark A a ∧ PlaneData (Flow.Contact A) a g ∧
    SignedRatio (Flow.Contact A) a g b x y z

theorem from_metric (m : Mobile Q e f i) (ch : Flow.Channel Q e A) (b : Bool) :
    Agree (FromMetric A b) (Dual Q e b) := by
  have read := (m.read ch).decodes
  intro x y z
  apply Iff.trans _ (read.contact.dual e b x y z).symm
  constructor
  · rintro ⟨a,_,u,d,val⟩
    obtain rfl := (read.unit a).mp u
    obtain ⟨_,n⟩ := Direction.plane_iff.mp d
    exact (signed_ratio n.panel (n.bootstrap.clean _) b x y z).mp val
  · intro val
    have n := (m.decode ch).1
    exact ⟨e,f,(read.unit e).mpr rfl,n.plane,(signed_ratio n.panel (n.bootstrap.clean _) b x y z).mpr val⟩

def RepeatArea (K A : X → X → X → Prop) (x y z : X) :=
  ∃ b, (Pole K ↔ b=false) ∧ FromMetric A b x y z

structure AreaReplay (Q : X → X → Prop) (e : X) (b : Bool) (K : X → X → X → Prop) : Prop where
  contact : Equivalent Q (TableEdges K)
  sign : Pole K ↔ b=false
  quadrance : Agree (ReadQ K) (Projective.quadrance Q e true)
  spread : Agree (ReadS K) (Projective.spread Q e true)
  arithmeticQ : Flow.Arithmetic Q e (ReadQ K)
  arithmeticS : Flow.Arithmetic Q e (ReadS K)
  replayQ : Agree K (FromMetric (ReadQ K) b)
  replayS : Agree K (FromMetric (ReadS K) b)
  repeatQ : Agree K (RepeatArea K (ReadQ K))
  repeatS : Agree K (RepeatArea K (ReadS K))

theorem area_sign (m : Mobile Q e f i) (val : Agree K (Dual Q e b)) : Pole K ↔ b=false :=
  val.pole.trans ((m.panel.sign_at b).1
    (fun h => m.bootstrap.clean e ((m.panel.table_edges b e e).mpr h)))

theorem repeat_area (m : Mobile Q e f i) (val : Agree K (Dual Q e b))
    (ch : Flow.Channel Q e A) : Agree K (RepeatArea K A) := by
  have sign := area_sign m val
  intro x y z
  have eq := (val x y z).trans (from_metric m ch b x y z).symm
  refine ⟨fun h => ⟨b,sign,eq.mp h⟩,?_⟩
  rintro ⟨d,test,area⟩
  have same : d=b := by
    cases d
    · exact (sign.mp (test.mpr rfl)).symm
    · cases b with
      | false => exact False.elim (Bool.noConfusion (test.mp (sign.mpr rfl)))
      | true => exact rfl
  exact eq.mpr (same ▸ area)

theorem area_replay (m : Mobile Q e f i) (val : Agree K (Dual Q e b)) :
    AreaReplay Q e b K := by
  have edges : Equivalent Q (TableEdges K) :=
    fun x y => (m.panel.table_edges b x y).trans (val.table x y).symm
  have n := m.transfer edges
  obtain ⟨q,s⟩ := reads (recognize m.panel val)
  have qu : Agree (ReadQ K) (Projective.quadrance Q e true) := fun x y z =>
    (q x y z).trans ((distance_iff n.panel true x y z).trans (edges.quadrance e true x y z).symm)
  have sp : Agree (ReadS K) (Projective.spread Q e true) := fun x y z =>
    (s x y z).trans ((angle_iff n.panel true x y z).trans (edges.spread e true x y z).symm)
  have cq : Flow.Channel Q e (ReadQ K) := .inl qu
  have cs : Flow.Channel Q e (ReadS K) := .inr sp
  have sign := area_sign m val
  exact ⟨edges,sign,qu,sp,(m.read cq).arithmetic,(m.read cs).arithmetic,
    fun x y z => (val x y z).trans (from_metric m cq b x y z).symm,
    fun x y z => (val x y z).trans (from_metric m cs b x y z).symm,
    repeat_area m val cq,repeat_area m val cs⟩

theorem signed_ratio_replay (m : Mobile Q e f i) (b : Bool) :
    AreaReplay Q e b (SignedRatio Q e f b) :=
  area_replay m (signed_ratio m.panel (m.bootstrap.clean e) b)

theorem from_metric_replay (m : Mobile Q e f i) (ch : Flow.Channel Q e A) (b : Bool) :
    AreaReplay Q e b (FromMetric A b) :=
  area_replay m (from_metric m ch b)

theorem area_input_reading (m : Mobile Q e f i) (ch : Flow.Channel Q e A) (b : Bool) :
    (Flow.IsQuadrance A ↔ Agree A (ReadQ (FromMetric A b))) ∧
    (¬ Flow.IsQuadrance A ↔ Agree A (ReadS (FromMetric A b))) := by
  have r := from_metric_replay m ch b
  have v := m.read ch
  exact ⟨v.first.trans ⟨fun h x y z => (h x y z).trans (r.quadrance x y z).symm,
    fun h x y z => (h x y z).trans (r.quadrance x y z)⟩,
    v.second.trans ⟨fun h x y z => (h x y z).trans (r.spread x y z).symm,
    fun h x y z => (h x y z).trans (r.spread x y z)⟩⟩

theorem area_state_iff : State K ↔ ∃ A b, Direction.Observed A ∧ Agree K (FromMetric A b) := by
  apply state_iff.trans
  constructor
  · intro h
    obtain ⟨e,_,_,b,m,_,_,val⟩ := h.output
    have ch := Basis.quad (TableEdges K) e
    exact ⟨_,b,Direction.observed_iff.mpr ⟨_,_,_,_,m,ch⟩,
      fun x y z => (val x y z).trans (from_metric m ch b x y z).symm⟩
  · rintro ⟨_,b,obs,val⟩
    obtain ⟨_,_,_,_,m,ch⟩ := Direction.observed_iff.mp obs
    exact raw_iff.mpr ⟨_,_,_,_,b,m,fun x y z => (val x y z).trans (from_metric m ch b x y z)⟩

#print axioms FromMetric
#print axioms from_metric
#print axioms RepeatArea
#print axioms AreaReplay
#print axioms area_sign
#print axioms repeat_area
#print axioms area_replay
#print axioms signed_ratio_replay
#print axioms from_metric_replay
#print axioms area_input_reading
#print axioms area_state_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw

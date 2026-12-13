import NativeSeedSolution

/-! A second, independent input criterion. The inputs use the earlier
point readings before attaching any of the new conclusions. Neither
the report nor a run containing the recovered inputs occurs here. -/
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

variable {K : X → X → X → Prop}

theorem ReciprocalPanel.axis_marks (h : ReciprocalPanel Q e f i) (x : X) :
    Projective.Mark Q e x ↔ Axis.Mark Q e f x :=
  ⟨fun m S start step => m S start (fun _ _ g s => step _ _ g ((h.plus_iff _ _ _).mp s)),
   fun m S start step => m S start (fun _ _ g s => step _ _ g ((h.plus_iff _ _ _).mpr s))⟩

theorem ReciprocalPanel.freshness (h : ReciprocalPanel Q e f i) :
    NoReturn Q e ↔ Axis.NoReturn Q e f :=
  ⟨fun clean _ _ m s => clean ((h.axis_marks _).mpr m) ((h.plus_iff _ _ _).mpr s),
   fun fresh {_ _} m s => fresh _ _ ((h.axis_marks _).mp m) ((h.plus_iff _ _ _).mp s)⟩

theorem ReciprocalPanel.readable_iff (h : ReciprocalPanel Q e f i) :
    (∃ x, Axis.Readable Q e f i x) ↔ Clear Q e :=
  (Axis.writable_iff ⟨h.no_box,h.moves,h.reflection,h.projection⟩).trans
    (h.freshness.symm.trans h.clear_iff.symm)

theorem ReciprocalPanel.readable_powers (h : ReciprocalPanel Q e f i) :
    (∃ x, Axis.Readable Q e f i x) ↔
    ∀ a x, Radial Q e a → Projective.Mark Q e x → AxisValue Q e (Projective.exponent Q e a x) :=
  h.readable_iff.trans (h.clear_iff.trans h.return_iff_values)

/-- The single readable address must be true under every drawing of
its index. The support equation ranges over all addresses. -/
structure Writing (Q : X → X → Prop) (e f i : X) : Prop where
  incidence : Incidence Q e f
  movements : Movements Q e
  reflection : Reflection Q e f i
  no_box : ¬ Box Q
  witness : ∃ x, Axis.Readable Q e f i x
  support : ∃ t, Axis.Initial Q e f t ∧ Axis.Support Q e f t (Axis.Readable Q e f i)

theorem Writing.frame (w : Writing Q e f i) : Axis.Frame Q e f i :=
  ⟨w.no_box,moves w.incidence w.movements,w.reflection,w.incidence.projection,
    (Axis.writable_iff ⟨w.no_box,moves w.incidence w.movements,
      w.reflection,w.incidence.projection⟩).mp w.witness⟩

theorem Writing.inputs (w : Writing Q e f i) : Three Q e f i := by
  obtain ⟨t,key,out⟩ := w.support
  have back := (Axis.support_congr (t:=t) (Axis.statement_iff w.frame)).mpr out
  exact pressure_iff.mp ((Axis.supported_iff w.frame key).mp back)

theorem writing_iff : Writing Q e f i ↔ Three Q e f i := by
  refine ⟨Writing.inputs,?_⟩
  intro h
  have p := panel_of_three h
  have pressure := pressure_iff.mpr h
  have frame := Axis.from_pressure pressure
  obtain ⟨t,key,_⟩ := Axis.initial_direct frame
  exact ⟨p.incidence,p.movements,p.reflection,p.no_box,p.readable_iff.mpr (p.clear_iff.mpr (no_return h)),
    t,key,(Axis.support_congr (Axis.statement_iff frame)).mp ((Axis.supported_iff frame key).mpr pressure)⟩

theorem Writing.restored (w : Writing Q e f i) :
    Exchange Q e f ∧ Limits Q e f i ∧ Clear Q e ∧ Recovery Q e f ∧ SupportedSeeds Q e f i := by
  have j := w.inputs
  have p := panel_of_three j
  exact ⟨p.exchange,limits j,p.readable_iff.mp w.witness,p.recover,supported_seeds.mp j⟩

structure Written (K : X → X → X → Prop) : Prop where
  entry : Populated K
  unit : ∀ {o u e a}, ConstantRow K o e → ConstantRow K u a → e=a
  writing : ∀ o e, ConstantRow K o e → ∃ f i, Writing (TableEdges K) e f i
  fixed : Agree K (Recompute K)

theorem written_iff : Written K ↔ Completed K := by
  constructor
  · intro c
    have g : ∀ o e, ConstantRow K o e →
        ∃ f i, Geometric (TableEdges K) e f i ∧ Limits (TableEdges K) e f i := by
      intro o e row
      obtain ⟨f,i,w⟩ := c.writing o e row
      exact ⟨f,i,geometric_limits.mpr w.inputs⟩
    refine ⟨⟨c.unit,?_,c.fixed⟩,c.entry,g⟩
    intro o e row
    obtain ⟨_,_,geo,_⟩ := g o e row
    exact ⟨_,_,geo⟩
  · rintro ⟨c,pop,g⟩
    refine ⟨pop,c.unique,?_,c.fixed⟩
    intro o e row
    obtain ⟨_,_,j⟩ := g o e row
    exact ⟨_,_,writing_iff.mpr (geometric_limits.mp j)⟩

theorem Written.read (w : Written K) :
    ∃ e f i b, Recognized K e f i ∧ SupportedSeeds (TableEdges K) e f i ∧
    (Pole K ↔ b=false) ∧ Agree K (Dual (TableEdges K) e b) ∧
    Recovery (TableEdges K) e f ∧ Clear (TableEdges K) e ∧
    (∀ a x, Radial (TableEdges K) e a → Projective.Mark (TableEdges K) e x →
      AxisValue (TableEdges K) e (Projective.exponent (TableEdges K) e a x)) ∧
    ∀ s, Completed (Dual (TableEdges K) e s) ∧ (Pole (Dual (TableEdges K) e s) ↔ s=false) := by
  obtain ⟨x,y,z,hit⟩ := w.entry
  obtain ⟨o,e,b,row,sign,_⟩ := (w.fixed x y z).mp hit
  obtain ⟨f,i,g⟩ := w.writing o e row
  have j := g.inputs
  have p := panel_of_three j
  have a := (written_iff.mp w).1.replay row p b sign
  obtain ⟨_,_,clear,recovery,sup⟩ := g.restored
  exact ⟨e,f,i,b,recognize p a,sup,sign.1 (p.clean_unit (no_return j)),a,recovery,clear,
    p.readable_powers.mp g.witness,fun s => complete_of_dual j s (fun _ _ _ => Iff.rfl)⟩

#print axioms ReciprocalPanel.readable_powers
#print axioms Writing.inputs
#print axioms writing_iff
#print axioms written_iff
#print axioms Written.read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed

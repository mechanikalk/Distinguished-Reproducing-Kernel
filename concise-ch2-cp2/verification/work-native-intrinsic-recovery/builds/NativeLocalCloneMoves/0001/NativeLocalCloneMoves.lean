import NativeLocalClone

/-! Transfer the pencil and projection observations. A projected
height lies on the first axis, so its representative remains unique
even when the projected point is the doubled corner. -/
set_option genInjectivity false
set_option maxHeartbeats 2100000
noncomputable section
namespace Concise.NativeIncidenceDiagram.Clone
open NativeIncidencePlane (Origin Radial Same Corner Grid Plus Times Opposite Conjugate AddPoint ChartMap)
open NativeCompletedScalarAlgebra
open NativeCauchyScalars (imag)
variable {X : Type} {Q : X → X → Prop} (C : ChartMap Q)
local notation "π" => collapse C
local notation "R" => relation C
local notation "E" => some C.E
local notation "F" => some C.F
local notation "I" => some (C.axisPoint imag)
variable {a b c d x y z : Option X}

theorem add (h : AddPoint R E F x y z) : AddPoint Q C.E C.F (π x) (π y) (π z) := by
  obtain ⟨u,v,w,t,j,k,hx,hy,hj,hk,hz⟩ := h
  exact ⟨π u,π v,π w,π t,π j,π k,(grid C).mp hx,(grid C).mp hy,
    (plus C).mp hj,(plus C).mp hk,(grid C).mp hz⟩

theorem scale (h : Scale R E F a x y) : Scale Q C.E C.F (π a) (π x) (π y) := by
  obtain ⟨ha,u,v,w,t,hx,hw,ht,hy⟩ := h
  exact ⟨(axis C).mp ha,π u,π v,π w,π t,(grid C).mp hx,(times C).mp hw,
    (times C).mp ht,(grid C).mp hy⟩

theorem pencils : LeanPencils R E F := by
  have p := chart_leanPencils C
  constructor
  · intro z
    obtain ⟨a,b,h⟩ := p.cover (π z)
    exact ⟨some a,some b,(grid C).mpr h⟩
  · intro a o x ho hx
    exact (axis_inj C ((axis C).mp hx.1)
      (p.strip _ _ _ ((origin C).mp ho) ((grid C).mp hx)).symm).symm
  · intro x a ha he
    exact p.reverse (π x) _ ((axis C).mp ha) he
  · intro a b c d x y u v hx hy hu hv hz he
    exact p.swap _ _ _ _ _ _ _ _ ((grid C).mp hx) ((grid C).mp hy)
      ((grid C).mp hu) ((grid C).mp hv)
      (hz.imp (origin C).mp (Or.imp (origin C).mp (origin C).mp)) he
  · intro y x z w u v a h hx hz hw hu hv
    exact p.lines (π y) _ _ _ _ _ _ (h.imp (axis C).mp (axis C).mp) hx hz
      (add C hw) (scale C hu) (add C hv)

theorem across : Across R E F a b c d ↔ Across Q C.E C.F (π a) (π b) (π c) (π d) := by
  constructor
  · rintro ⟨x,y,k,hx,hy,hk,hs⟩
    exact ⟨π x,π y,π k,(grid C).mp hx,(grid C).mp hy,(corner C).mp hk,(same C).mp hs⟩
  · rintro ⟨x,y,k,hx,hy,hk,hs⟩
    exact ⟨some x,some y,some k,(grid C).mpr hx,(grid C).mpr hy,(corner C).mpr hk,(same C).mpr hs⟩

theorem pair : RayPair R E F a b c d ↔ RayPair Q C.E C.F (π a) (π b) (π c) (π d) := by
  constructor
  · rintro ⟨x,y,hx,hy,hr⟩
    exact ⟨π x,π y,(grid C).mp hx,(grid C).mp hy,radial C hr⟩
  · rintro ⟨x,y,hx,hy,hr⟩
    exact ⟨some x,some y,(grid C).mpr hx,(grid C).mpr hy,radial_some C hr⟩

theorem moves : PencilMoves R E F := by
  have p := chart_moves C
  refine ⟨pencils C,⟨?_,?_⟩,?_,?_⟩
  · intro a b c ha hb hc
    obtain ⟨d,hd⟩ := p.diagonal.cross _ _ _ ((axis C).mp ha) ((axis C).mp hb) ((axis C).mp hc)
    refine ⟨some d,fun t => ?_⟩
    constructor
    · intro h
      exact axis_inj C ((axis C).mp h.axes.2.2.2) ((hd _).mp ((across C).mp h))
    · rintro rfl
      exact (across C).mpr ((hd _).mpr rfl)
  · intro a b c d h
    exact (across C).mpr (p.diagonal.flip _ _ _ _ ((across C).mp h))
  · obtain ⟨U,ho,he,hu⟩ := p.rise
    refine ⟨fun a b => U (π a) (π b),fun _ h => ho _ ((origin C).mp h),?_,?_⟩
    · intro a ha
      obtain ⟨b,hb⟩ := he _ ((axis C).mp ha)
      exact ⟨some b,hb⟩
    · intro a b c d u v h h₁ h₂
      exact (across C).mpr (hu _ _ _ _ _ _ ((across C).mp h) h₁ h₂)
  · intro o b c d u v ho hu hv hp
    exact (pair C).mpr (p.shear _ _ _ _ _ _ ((origin C).mp ho)
      ((across C).mp hu) ((across C).mp hv) ((pair C).mp hp))

theorem projection : Projection R E F := by
  intro a b z t hz hn ht
  obtain ⟨u,y,hu,hr,unique⟩ := (chart_rays C).projection _ _ _ _ ((grid C).mp hz)
    (fun h => hn ⟨(origin C).mpr h.1,(vertical C).mpr h.2⟩) ((axis C).mp ht)
  obtain ⟨v,rfl,hv⟩ := lift_left C hr
  refine ⟨v,some y,(grid C).mpr hu,hv,?_⟩
  intro z' b' w hz' hw hr'
  exact axis_inj C ((axis C).mp hw.2.1)
    (unique _ _ _ ((grid C).mp hz') ((grid C).mp hw) (radial C hr'))

#print axioms pencils
#print axioms moves
#print axioms projection
end Concise.NativeIncidenceDiagram.Clone

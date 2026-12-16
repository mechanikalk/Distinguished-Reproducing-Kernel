import NativeIntrinsicSolution
import NativeJointRecovery
import NativeSingleAmbiguity

/-! The first two outputs determine a description and the entire prepared
state history for any specified contents. No future signs, selected
dimension, report, chart labeling, or proof numbers are parameters of
the consistency test. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000
namespace Concise.NativeIncidenceDiagram
open NativeRelationSelection (orthogonal)
open NativeIncidenceClaims (fullBits)
variable {X I : Type} {k j : X → X → X} {cells : I → X → X}
variable {d : Description X} {p : Nat → PointState X (Book.Bank I)}

def Solves (k j : X → X → X) (cells : I → X → X) (d : Description X)
    (p : Nat → PointState X (Book.Bank I)) :=
  Nonempty (Relabel (@orthogonal d.dimension) d.relation) ∧ Report d.relation d.report ∧
  Book.Extension d.relation ⟨d.e,d.f,cells⟩ (p 0) ∧
  Step d.relation d.firstSign (p 0) k (p 1) ∧ Step d.relation d.nextSign (p 1) j (p 2) ∧
  ∀ n, ∃ sign w, Step d.relation sign (p n) w (p (n+1))

private theorem eq_state {s t : PointState X I} (h : SameState s t) : s=t := by
  obtain ⟨e,f,c⟩ := s
  obtain ⟨a,b,d⟩ := t
  have he : e=a := h.1
  have hf : f=b := h.2.1
  have hc : c=d := funext fun i => funext (h.2.2 i)
  rw [he,hf,hc]

theorem Solves.fits (h : Solves k j cells d p) : Fits k j cells d := by
  obtain ⟨l,b,h₀,h₁,h₂,_⟩ := h
  have he : Book.project (p 0)=(⟨d.e,d.f,cells⟩ : PointState X I) :=
    eq_state ⟨h₀.1,h₀.2.1,h₀.2.2.1⟩
  exact ⟨l,b,_,_,he ▸ Book.project_step h₁,Book.project_step h₂⟩

/-- Only the states and the first two signs are determined. The signs
used to observe later states remain free. -/
theorem Solves.unique {c : Description X} {q : Nat → PointState X (Book.Bank I)}
    (h : Solves k j cells d p) (g : Solves k j cells c q) : d=c ∧ p=q := by
  have hd := h.fits.unique g.fits
  subst c
  have hm := h.fits.decoded.1
  obtain ⟨⟨r⟩,_,hp,hs,_,np⟩ := h
  obtain ⟨_,_,hq,_,_,nq⟩ := g
  have l : Relabel (@orthogonal 2) d.relation := hm ▸ r
  have hf : Frame d.relation d.e d.f := by
    have ha := hs.1
    rw [hp.1,hp.2.1] at ha
    exact ha
  obtain ⟨u,_,hu⟩ := Book.prepare l ⟨d.e,d.f,cells⟩ hf
  have he := (eq_state (hu _ hq)).trans (eq_state (hu _ hp)).symm
  have hp' : Ready d.relation (p 0) := hs.1
  have hq' : SameState (q 0) (p 0) := by rw [he]; exact ⟨rfl,rfl,fun _ _ => rfl⟩
  refine ⟨rfl,funext fun n => ?_⟩
  exact (eq_state (history_unique l _ hp' p ⟨rfl,rfl,fun _ _ => rfl⟩ np n)).trans
    (eq_state (history_unique l _ hp' q hq' nq n)).symm

/-- Extend the recovered frame with its proof registers. Show that the
observed outputs themselves occur at times zero and one. -/
theorem Fits.extend (h : Fits k j cells d) :
    ∃ p, Solves k j cells d p ∧
      ∃ l : Relabel (@orthogonal 2) d.relation, ∀ n,
        Book.Realizes l (p n) ∧ SameState (p (n+4)) (p n) ∧
        ¬SameState (p (n+1)) (p n) ∧ ¬SameState (p (n+2)) (p n) ∧
        ¬SameState (p (n+3)) (p n) := by
  have hm := h.decoded.1
  obtain ⟨⟨r⟩,b,t,v,hs,ht⟩ := h
  have l : Relabel (@orthogonal 2) d.relation := hm ▸ r
  let s : PointState X I := ⟨d.e,d.f,cells⟩
  have hr : Ready d.relation s := hs.1
  obtain ⟨u,hu,_,hu',hist⟩ := Book.history l s hr
  let p := orbit l u hu'
  have he : Readout d.relation (p 0).e (p 0).f d.firstSign k := by
    change Readout d.relation u.e u.f _ _
    rw [hu.1,hu.2.1]
    exact step_readout l hs
  have hh : SameState t (orbit l s hr 1) :=
    ((step_at_orbit l s hr 0 s ⟨rfl,rfl,fun _ _ => rfl⟩ _ _ _).mp hs).2
  have ha : (p 1).e=t.e := (hist 1).1.1.trans hh.1.symm
  have hf : (p 1).f=t.f := (hist 1).1.2.1.trans hh.2.1.symm
  have hj : Readout d.relation (p 1).e (p 1).f d.nextSign j := by
    rw [ha,hf]
    exact step_readout l ht
  refine ⟨p,⟨⟨r⟩,b,hu,generated (orbit_rotation l u hu' 0) he,
    generated (orbit_rotation l u hu' 1) hj,?_⟩,l,fun n =>
    ⟨(hist n).2.1,orbit_four l u hu' n,orbit_short l u hu' n⟩⟩
  intro n
  obtain ⟨w,hw,_⟩ := (hist n).2.2 true
  exact ⟨true,w,hw⟩

theorem output_solution (k j : X → X → X) (cells : I → X → X) :
    (Realizable (Incidence k) ∧ Consistent k j) ↔
    ∃ d p, Solves k j cells d p ∧
      (∀ c q, Solves k j cells c q → c=d ∧ q=p) ∧
      d.dimension=2 ∧ d.relation=Incidence k ∧ d.report=fullBits ∧
      ∃ l : Relabel (@orthogonal 2) d.relation, ∀ n,
        Book.Realizes l (p n) ∧ SameState (p (n+4)) (p n) ∧
        ¬SameState (p (n+1)) (p n) ∧ ¬SameState (p (n+2)) (p n) ∧
        ¬SameState (p (n+3)) (p n) := by
  constructor
  · intro h
    obtain ⟨d,hd,_⟩ := (joint_recovery k j cells).mp h
    obtain ⟨p,hp,hh⟩ := hd.extend
    obtain ⟨hm,hq,hb,_⟩ := hd.decoded
    exact ⟨d,p,hp,fun _ _ g => g.unique hp,hm,hq,hb,hh⟩
  · rintro ⟨_,_,h,_⟩
    exact h.fits.checks

#print axioms Solves.unique
#print axioms output_solution
end Concise.NativeIncidenceDiagram

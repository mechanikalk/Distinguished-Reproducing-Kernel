import NativeTableResponsePath
import NativeTableResponseTimed

/-! On commuting products a path with either order at each step also follows the alternating rule. The anchor requires just the inclusion of alternating paths. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

variable {K : X → X → X → Prop} {U V : X → X → Prop} {h : X}

theorem choice_advance (p : Spine Q e f o) (c : Abelian Q e f) (u : Dilation Q U)
    (v : Dilation Q V) (rr : Radial Q e r) :
    Advance Q e U V r s ↔ Advance Q e V U r s := by
  obtain ⟨_,ux⟩ := u.total e
  obtain ⟨_,vk⟩ := v.total e
  obtain ⟨_,prod⟩ := p.product (u.ray ux) (v.ray vk)
  obtain ⟨_,add⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (.inl rfl) (product_axis prod)
  exact (advance_iff p u v ux vk prod add rr).trans
    (advance_iff p v u vk ux (c prod) add rr).symm

theorem choice_run (p : Spine Q e f o) (c : Abelian Q e f) (u : Dilation Q U)
    (v : Dilation Q V) (path : Path Q e U V z t) : Run Q e U V z t := by
  let P := fun a b => Radial Q e a ∧ Run Q e U V a b ∧ Run Q e V U a b
  have base : P e e := ⟨.inl rfl,start Q e U V,start Q e V U⟩
  suffices P z t from this.2.1
  refine path P base ?_
  rintro a b r s ⟨ra,d,g⟩ step tick
  have flip := choice_advance (s := r) p c u v ra
  have adv := step.elim (fun i => i) flip.mpr
  exact ⟨adv.1,g.next adv tick,d.next (flip.mp adv) tick⟩

theorem choice_sync (p : Spine Q e f o) (c : Abelian Q e f) :
    Responds Q e K ↔ Synchronizes Q e K := by
  have eq (U V : X → X → Prop) (u : Dilation Q U) (v : Dilation Q V) (z : X) :
      (∃ t, K e e t ∧ Path Q e U V z t) ↔ ∃ t, K e e t ∧ Run Q e U V z t := by
    constructor
    · rintro ⟨_,kt,g⟩
      exact ⟨_,kt,choice_run p c u v g⟩
    · rintro ⟨_,kt,g⟩
      exact ⟨_,kt,g.path⟩
  exact ⟨fun h D E x y k d g i j r s z => (h D E x y k d g i j r s z).trans (eq D E d g z),
    fun h D E x y k d g i j r s z => (h D E x y k d g i j r s z).trans (eq D E d g z).symm⟩

theorem choice_unit (p : Spine Q e f o) (rule : Responds Q e K) (test : Sample Q e f K)
    (rx : Radial Q e x) (ex : Plus Q e f e x h) (sq : Times Q e f h h l)
    (cu : Times Q e f l h t) : K x e t := by
  obtain ⟨_,_,_,a,b,d⟩ := diagonal_exists p
  obtain ⟨U,u,ux⟩ := p.moves.dilations x rx
  have v := identity_dilation Q
  have r := (return_iff p u v ux rfl (p.unit_right rx) (p.unit_left rx) ex ex sq cu).mpr rfl
  exact (rule U Eq x e e u v ux rfl (.inl rfl) (probe_adjoint p (adjoint_unit p)) t).mpr
    ⟨_,((sample_iff p a b d).mp test _).mpr rfl,(depth_forward p a b d r).path⟩

theorem free_anchor (h : FreeData K e f o) : Anchor (KernelEdges K) e := by
  obtain ⟨localData,probes,rule,test⟩ := h
  have p := localData.spine
  have m := Seed.moves p.incidence p.moves
  have one : Radial (KernelEdges K) e e := .inl rfl
  have ee := p.unit_right one
  have ro : Radial (KernelEdges K) e o := zero_axis p.origin
  have row : ConstantRow K o e := by
    intro y
    have r : Projective.pairing (KernelEdges K) e o y o := by
      refine ⟨ro,?_⟩
      exact fun _ _ _ => ⟨fun t => (p.origin _ t).elim,fun t => (p.origin _ t).elim⟩
    exact (project_label p probes r).mpr
      (choice_unit p rule test ro (m.plus_zero one p.origin) ee ee)
  obtain ⟨x,sum⟩ := m.solve p.origin one ro
  have neg := (p.incidence.projective_plus p.moves _ _ _).mpr (m.commute p.origin sum)
  have zz := p.times_zero_right ro
  have value := choice_unit p rule test neg.1 sum zz zz
  exact ⟨o,x,p.origin,neg.1,neg.2.2.2,o,e,value,row⟩

#print axioms choice_advance
#print axioms choice_run
#print axioms choice_sync
#print axioms choice_unit
#print axioms free_anchor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction

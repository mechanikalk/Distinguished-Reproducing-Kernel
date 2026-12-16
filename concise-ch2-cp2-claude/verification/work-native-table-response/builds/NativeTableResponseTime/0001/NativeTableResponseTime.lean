import NativeTableResponseSequence
import NativeTableResponseAtLine

/-! The measured unit response admits all alternating paths of length three. This inclusion already determines the incident opposite of the mark. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

variable {K : X → X → X → Prop} {h : X}
variable (p : Spine Q e f o)
include p

theorem sample_iff (two : Plus Q e f e e h) (sq : Times Q e f h h l) (cu : Times Q e f l h t) :
    Sample Q e f K ↔ ∀ z, K e e z ↔ z=t := by
  have one : Radial Q e e := .inl rfl
  have ee := p.unit_right one
  have value (z : X) : Response Q e f e e e f z ↔ z=t :=
    line_response p one one (adjoint_unit p) ee ee two two sq cu
  constructor
  · rintro ⟨⟨w,kw⟩,test⟩ z
    obtain rfl := (value w).mp (test w kw)
    exact ⟨fun kz => (value z).mp (test z kz),fun eq => eq.symm ▸ kw⟩
  · intro rule
    exact ⟨⟨t,(rule t).mpr rfl⟩,fun z kz => (value z).mpr ((rule z).mp kz)⟩

theorem synchronized_includes (sync : Synchronizes Q e K) (test : Sample Q e f K) :
    ∀ U V x y k, Dilation Q U → Dilation Q V → U e x → V e k →
    Radial Q e y → SameProbes Q e y k e → ∀ z, Return Q e U V z → K x y z := by
  have one : Radial Q e e := .inl rfl
  have ee := p.unit_right one
  obtain ⟨h,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin one one
  obtain ⟨_,sq⟩ := p.product two.1 two.1
  obtain ⟨t,cu⟩ := p.product (product_axis sq) two.1
  have kt := ((sample_iff p two sq cu).mp test t).mpr rfl
  have ident := identity_dilation Q
  obtain ⟨_,_,d₁,d₂,d₃⟩ := (return_iff p ident ident rfl rfl ee ee two two sq cu).mpr rfl
  rintro U V x y k u v ux vk ry probes z ⟨_,_,s₁,s₂,s₃⟩
  have run := (((start Q e V U).next s₁ d₁).next s₂ d₂).next s₃ d₃
  exact (sync U V x y k u v ux vk ry probes z).mpr ⟨t,kt,run⟩

theorem time_unit (sync : Synchronizes Q e K) (test : Sample Q e f K)
    (rx : Radial Q e x) (ex : Plus Q e f e x h) (sq : Times Q e f h h l)
    (cu : Times Q e f l h t) : K x e t := by
  obtain ⟨U,u,ux⟩ := p.moves.dilations x rx
  have v := identity_dilation Q
  exact synchronized_includes p sync test U Eq x e e u v ux rfl (.inl rfl)
    (probe_adjoint p (adjoint_unit p)) t
    ((return_iff p u v ux rfl (p.unit_right rx) (p.unit_left rx) ex ex sq cu).mpr rfl)

theorem time_anchor (probes : PreservesProbes Q K) (sync : Synchronizes Q e K)
    (test : Sample Q e f K) (edge : ∀ x, KernelEdges K x e → Q x e) : Anchor Q e := by
  have m := Seed.moves p.incidence p.moves
  have one : Radial Q e e := .inl rfl
  have ee := p.unit_right one
  have ro : Radial Q e o := zero_axis p.origin
  have row : ConstantRow K o e := by
    intro y
    have r : Projective.pairing Q e o y o := by
      refine ⟨ro,?_⟩
      exact fun _ _ _ => ⟨fun t => (p.origin _ t).elim,fun t => (p.origin _ t).elim⟩
    have same := (probe_equal p r (probe_unit p ro)).mpr rfl
    exact (probes o y o e same e).mpr (time_unit p sync test ro (m.plus_zero one p.origin) ee ee)
  obtain ⟨x,sum⟩ := m.solve p.origin one ro
  have neg := (p.incidence.projective_plus p.moves _ _ _).mpr (m.commute p.origin sum)
  have zz := p.times_zero_right ro
  have value := time_unit p sync test neg.1 sum zz zz
  exact ⟨o,x,p.origin,neg.1,neg.2.2.2,edge x ⟨o,e,value,row⟩⟩

#print axioms sample_iff
#print axioms synchronized_includes
#print axioms time_unit
#print axioms time_anchor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction

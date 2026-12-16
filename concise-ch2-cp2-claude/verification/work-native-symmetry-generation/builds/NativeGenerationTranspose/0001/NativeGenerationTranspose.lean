import NativeGenerationFrame
import NativeGenerationProbesCore

/-! A permutation transposing the two inputs of the dilation probes
already preserves incidence. The unit test fixes its scalar response.
Conversely a marked reflection transposes the probe profiles. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Opposite Times Pairing)
open PencilMoves (zero_axis gram_axis)
variable {X : Type} {Q D : X → X → Prop} {e f i u w x y : X}

def Anchor (Q : X → X → Prop) (e : X) :=
  ∃ o v, Origin Q o ∧ Radial Q e v ∧ IntrinsicSum Q v e o ∧ Q v e

def Transpose (Q : X → X → Prop) (e f : X) :=
  ∃ g : X → X, (∀ {x y}, g x = g y → x=y) ∧ (∀ y, ∃ x, g x = y) ∧
    g e=e ∧ g f=f ∧ ∀ x y, SameProbes Q x y (g y) (g x)

theorem identity_probe (x y : X) : ProbeHit Q Eq x y ↔ Q x y :=
  ⟨fun ⟨_,eq,h⟩ => eq.symm ▸ h,fun h => ⟨y,rfl,h⟩⟩

theorem identity_dilation (Q : X → X → Prop) : Dilation Q Eq := by
  refine ⟨fun x => ⟨x,rfl⟩,fun g => .inl g,?_⟩
  rintro _ _ _ _ _ _ h rfl rfl
  exact h

theorem transpose_respects (h : Frame Q e f) (m : Movements Q e) (sw : Sweep Q e)
    {g : X → X} (test : ∀ x y, SameProbes Q x y (g y) (g x)) (x y : X) :
    Q x y ↔ Q (g x) (g y) := by
  have eq : Q x y ↔ Q (g y) (g x) :=
    (identity_probe x y).symm.trans ((test x y Eq (identity_dilation Q)).trans (identity_probe _ _))
  exact eq.trans ⟨h.symmetric m sw _ _,h.symmetric m sw _ _⟩

theorem anchor_edge (p : Seed.Incidence Q e f) (m : Movements Q e)
    (anc : Anchor Q e) (ru : Radial Q e u) : Q e u ↔ Opposite Q e f e u := by
  obtain ⟨o,v,ho,rv,add,hit⟩ := anc
  have j := moves p m
  have back := (p.projective_plus m _ _ _).mp ⟨rv,.inl rfl,zero_axis ho,add⟩
  have neg := j.commute ho back
  constructor
  · intro edge
    have eq := p.unique ho rv ru (p.chord hit ((p.reverse _ _ (.inl ru)).mp edge))
    exact ⟨o,ho,eq ▸ neg⟩
  · rintro ⟨_,hz,k⟩
    have eq := j.cancel ho neg (j.zero_unique hz ho ▸ k)
    exact (p.reverse _ _ (.inl ru)).mpr (eq ▸ hit)

theorem mirror_of_transpose (h : Frame Q e f) (m : Movements Q e) (sw : Sweep Q e)
    (anc : Anchor Q e) (tr : Transpose Q e f) : MirrorAt Q e f := by
  obtain ⟨g,inj,onto,ge,gf,test⟩ := tr
  let r : Relabel Q Q := ⟨g,inj,onto,transpose_respects h m sw test⟩
  refine ⟨r,ge,gf,?_⟩
  intro x w rx rw
  have p := h.incidence m sw
  have rg : Radial Q e (g x) := ge ▸ (r.radial e x).mp rx
  obtain ⟨o,ho⟩ := h.origin
  obtain ⟨D,d,dw⟩ := m.dilations w rw
  have eq := test x e D d
  rw [ge] at eq
  constructor
  · intro wx
    obtain ⟨u,du,hit⟩ := eq.mp ⟨w,dw,h.symmetric m sw _ _ wx⟩
    exact ⟨u,p.product m d dw rg du,(anchor_edge p m anc (p.axis_image m d dw rg du)).mp hit⟩
  · rintro ⟨c,mul,neg⟩
    obtain ⟨u,du⟩ := d.total (g x)
    have same := p.rays.single mul (p.product m d dw rg du)
    have hit := (anchor_edge p m anc (p.axis_image m d dw rg du)).mpr (same ▸ neg)
    obtain ⟨z,dz,edge⟩ := eq.mpr ⟨u,du,hit⟩
    have zw := p.unique ho (d.ray dz) rw (d.compatible p.unit ident dz dw)
    exact h.symmetric m sw _ _ (zw ▸ edge)

theorem anchor_of_panel (p : ReciprocalPanel Q e f i) : Anchor Q e := by
  obtain ⟨_,ho⟩ := p.incidence.origin
  obtain ⟨v,add⟩ := p.moves.solve ho (a:=e) (.inl rfl) (zero_axis ho)
  have g := (p.plus_iff _ _ _).mpr (p.moves.commute ho add)
  exact ⟨_,v,ho,g.1,g.2.2.2,(p.toPanel.edge (Direction.pair_first p
    (p.incidence.axis ho g.1))).mpr ⟨_,ho,add⟩⟩

theorem transpose_of_panel (p : ReciprocalPanel Q e f i) : Transpose Q e f := by
  obtain ⟨g,ge,gf,act⟩ := p.moves.conj_map p.reflection
  refine ⟨g.send,g.inj,g.onto,ge,gf,?_⟩
  intro x y
  obtain ⟨a,pair⟩ := p.moves.pairing_exists p.reflection p.projection x y
  obtain ⟨_,ca⟩ := p.moves.conjugate_exists p.reflection (gram_axis pair)
  have sent := (g.pairing _ _ _ _ _).mp pair
  rw [ge,gf,act ca] at sent
  have back := p.hermitian sent (p.moves.conj_involutive p.reflection p.projection p.no_box ca)
  exact (same_probes_iff p pair back).mpr rfl

theorem transpose_iff_thin (h : Frame Q e f) (m : Movements Q e) (sw : Sweep Q e)
    (thin : Thin Q) : MirrorAt Q e f ↔ Anchor Q e ∧ Transpose Q e f := by
  refine ⟨fun r => ?_,fun ⟨a,t⟩ => mirror_of_transpose h m sw a t⟩
  obtain ⟨_,v⟩ := Direction.plane_iff.mp (h.plane m r thin sw)
  exact ⟨anchor_of_panel v.panel,transpose_of_panel v.panel⟩

#print axioms identity_probe
#print axioms identity_dilation
#print axioms transpose_respects
#print axioms anchor_edge
#print axioms mirror_of_transpose
#print axioms anchor_of_panel
#print axioms transpose_of_panel
#print axioms transpose_iff_thin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation

import NativePolarHermitian
import NativePolarRelabel

/-! The compact spread detects incidence, and the entire signed
metric specification follows without choosing a completed field. -/
set_option genInjectivity false
set_option maxHeartbeats 2700000
namespace Concise.NativeIncidenceDiagram.LocalBook.Three
open NativeIncidencePlane (Origin Radial Pairing Conjugate Plus Times Inverse Opposite)
variable {X : Type} {Q : X → X → Prop} {e f i x y z : X}
variable (h : Three Q e f i)
include h

theorem incident (x y t : X) (s : Spread Q e f true x y t) : Origin Q t ↔ Q x y := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,m⟩ := s
  obtain ⟨_,hp⟩ := p.pairing_exists r pr x y
  exact (p.spread_zero r pr m).trans
    ((p.zero_compact_form r pr hp).trans (h.edge_pairing hp).symm)

theorem symmetric (x y : X) : Q x y ↔ Q y x := by
  have flip (u v : X) (g : Q u v) : Q v u := by
    obtain ⟨_,p,r,pr,_⟩ := h.ground
    obtain ⟨t,hp⟩ := p.pairing_exists r pr u v
    have rt : Radial Q e t := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hs⟩ := hp; exact hs.1
    obtain ⟨_,ct⟩ := p.conjugate_exists r rt
    exact (h.edge_pairing (h.hermitian hp ct)).mpr
      ((p.conj_opposite r (p.conj_unit r) ct).mp ((h.edge_pairing hp).mp g))
  exact ⟨flip x y,flip y x⟩

theorem irreflexive (x : X) : ¬ Q x x := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,hp⟩ := p.pairing_exists r pr x x
  intro hit
  obtain ⟨_,hs,ho⟩ := (p.zero_compact_form r pr hp).mpr ((h.edge_pairing hp).mp hit)
  exact h.compact_diagonal hs ho

theorem metric_laws : MetricLaws Q e f := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  refine ⟨?_,fun _ _ => h.anisotropy,?_,h.compact_total,p.boundary r pr,
    p.metric_iff r pr,?_,fun _ _ _ _ _ => h.normalized,h.separates,h.incident⟩
  · intro u v
    obtain ⟨a,ha⟩ := p.pairing_exists r pr u v
    exact ⟨a,ha,fun _ hb => p.pairing_unique r pr hb ha⟩
  · intro u hu
    constructor
    · intro hn
      obtain ⟨a,_,_,b,c,d,_⟩ := (h.inverse u hu).mp hn
      exact ⟨a,b,b,c,fun _ hw => d _ (.inl hw)⟩
    · rintro ⟨_,_,b,_⟩
      exact (p.factors_nonzero r pr b (p.unit_from_reflection r)).1
  · intro s u v q t m
    exact ⟨fun _ => ⟨fun ⟨_,w⟩ => (p.metric_unique r pr w m).1,fun eq => eq.symm ▸
      (show Quadrance Q e f s u v q from ⟨_,m⟩)⟩,fun _ =>
      ⟨fun ⟨_,w⟩ => (p.metric_unique r pr w m).2,fun eq => eq.symm ▸
        (show Spread Q e f s u v t from ⟨_,m⟩)⟩⟩⟩

#print axioms incident
#print axioms symmetric
#print axioms irreflexive
#print axioms metric_laws
end Concise.NativeIncidenceDiagram.LocalBook.Three

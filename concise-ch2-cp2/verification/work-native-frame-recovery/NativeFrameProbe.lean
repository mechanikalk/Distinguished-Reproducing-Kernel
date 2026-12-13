import NativeCodeSolution

/-! The radial tests of a point determine the entire pairing with it.
A dilation different from the unit cannot share an incident target
with the original point. At the unit use the original point itself. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Pairing Same Opposite Times)
open PencilMoves (gram_axis)

variable {X : Type} {Q : X → X → Prop} {e f i x y z k t u v s : X}

private theorem probe_unit (h : Three Q e f i) (a : Opposite Q e f e u)
    (b : Opposite Q e f e v) (m : Times Q e f s u v) : s=e := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨o,ho,au⟩ := a
  obtain ⟨w,hw,av⟩ := b
  have eq := p.cancel ho au ((p.zero_unique hw ho) ▸ av)
  have nz : ¬ Origin Q u := by
    intro zero
    have one : e=o := p.single ho (p.plus_zero (.inl rfl) zero) au
    exact p.unit_from_reflection r (one.symm ▸ ho)
  have hu := ((p.vertical ho).mpr au).axes.2.1
  exact p.right_cancel r pr h.no_box nz m (eq ▸ p.one_times hu)

theorem probe_multiple (h : Three Q e f i) (k : X) (hs : Radial Q e s) :
    ∃ z, Scale Q e f s k z ∧ Radial Q k z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  rcases p.axis_eq_or_ne r hs (.inl rfl) with eq | ne
  · subst s
    obtain ⟨a,b,g⟩ := p.grid.cover k
    exact ⟨k,⟨hs,a,b,a,b,g,p.one_times g.1,p.one_times g.2.1,g⟩,.inl rfl⟩
  · obtain ⟨z,m⟩ := p.gram_multiple r pr hs k
    refine ⟨z,m,.inr ?_⟩
    rintro ⟨w,kw,zw⟩
    obtain ⟨_,g⟩ := p.pairing_exists r pr k w
    obtain ⟨_,j⟩ := p.pairing_exists r pr z w
    exact ne (probe_unit h ((h.edge_pairing g).mp kw) ((h.edge_pairing j).mp zw)
      (p.gram_scale r pr h.no_box m g j))

theorem probe_test (h : Three Q e f i) (m : Scale Q e f s k z)
    (g : Pairing Q e f x k u) : Q u s ↔ Q x z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,c⟩ := p.conjugate_exists r (gram_axis g)
  obtain ⟨_,j⟩ := p.pairing_exists r pr z x
  have mult := p.gram_scale r pr h.no_box m (h.hermitian g c) j
  apply (h.symmetric u s).trans
  apply (c.2.2 s m.1).trans
  apply Iff.trans _ ((h.edge_pairing j).symm.trans (h.symmetric z x))
  exact ⟨fun ⟨_,t,b⟩ => (p.full_rays r pr).single t mult ▸ b,fun b => ⟨_,mult,b⟩⟩

theorem probe_rows_equal (h : Three Q e f i) (same : Same Q k x y)
    (hp : Pairing Q e f x k u) (hq : Pairing Q e f y k v) : u=v := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  apply p.grid.strip_eq _ (gram_axis hq) ho (p.on_axis (gram_axis hp) ho)
  intro a ha
  obtain ⟨z,m,hz⟩ := probe_multiple h k ha
  exact (probe_test h m hq).trans ((same z hz).symm.trans (probe_test h m hp).symm)

theorem probe_equal (h : Three Q e f i) (gk : Grid Q e f e t k) (same : Same Q k x y)
    (hp : Pairing Q e f x k u) (hq : Pairing Q e f y k v) : u=v := by
  obtain ⟨_,_⟩ := gk
  exact probe_rows_equal h same hp hq

theorem same_of_probe (h : Three Q e f i) (gk : Grid Q e f e t k)
    (hp : Pairing Q e f x k u) (hq : Pairing Q e f y k u) : Same Q k x y := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  intro z hz
  obtain ⟨a,b,gz⟩ := p.grid.cover z
  have mt : Times Q e f a t b := ⟨z,k,gz,gk,hz⟩
  have m : Scale Q e f a k z := ⟨gz.1,e,t,a,b,gk,p.times_one r gz.1,mt,gz⟩
  exact (probe_test h m hp).symm.trans (probe_test h m hq)

theorem probe_iff (h : Three Q e f i) (gk : Grid Q e f e t k)
    (hp : Pairing Q e f x k u) (hq : Pairing Q e f y k v) : Same Q k x y ↔ u=v :=
  ⟨fun same => probe_equal h gk same hp hq,fun eq => same_of_probe h gk hp (eq.symm ▸ hq)⟩

#print axioms probe_multiple
#print axioms probe_test
#print axioms probe_rows_equal
#print axioms probe_equal
#print axioms same_of_probe
#print axioms probe_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile

import NativeSeedReversal

/-! Recover the meaning of a whole ray of comparison tests under
reciprocity. The argument uses only incidence and the finite diagrams.
In particular the two scalar variables need not be limits. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}


namespace ReciprocalPanel
private theorem probe_unit (h : ReciprocalPanel Q e f i) (a : Opposite Q e f e u)
    (b : Opposite Q e f e v) (m : Times Q e f s u v) : s=e := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨o,ho,au⟩ := a
  obtain ⟨w,hw,av⟩ := b
  have eq := p.cancel ho au ((p.zero_unique hw ho) ▸ av)
  have nz : ¬ Origin Q u := by
    intro zero
    have one : e=o := p.single ho (p.plus_zero (.inl rfl) zero) au
    exact p.unit_from_reflection r (one.symm ▸ ho)
  have hu := ((p.vertical ho).mpr au).axes.2.1
  exact p.right_cancel r pr h.no_box nz m (eq ▸ p.one_times hu)

theorem probe_multiple (h : ReciprocalPanel Q e f i) (k : X) (hs : Radial Q e s) :
    ∃ z, Scale Q e f s k z ∧ Radial Q k z := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  rcases p.axis_eq_or_ne r hs (.inl rfl) with eq | ne
  · subst s
    obtain ⟨a,b,g⟩ := p.grid.cover k
    exact ⟨k,⟨hs,a,b,a,b,g,p.one_times g.1,p.one_times g.2.1,g⟩,.inl rfl⟩
  · obtain ⟨z,m⟩ := p.gram_multiple r pr hs k
    refine ⟨z,m,.inr ?_⟩
    rintro ⟨w,kw,zw⟩
    obtain ⟨_,g⟩ := p.pairing_exists r pr k w
    obtain ⟨_,j⟩ := p.pairing_exists r pr z w
    exact ne (probe_unit h ((h.toPanel.edge g).mp kw) ((h.toPanel.edge j).mp zw)
      (p.gram_scale r pr h.no_box m g j))

theorem probe_test (h : ReciprocalPanel Q e f i) (m : Scale Q e f s k z)
    (g : Pairing Q e f x k u) : Q u s ↔ Q x z := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨_,c⟩ := p.conjugate_exists r (gram_axis g)
  obtain ⟨_,j⟩ := p.pairing_exists r pr z x
  have mult := p.gram_scale r pr h.no_box m (h.hermitian g c) j
  apply (h.symmetric u s).trans
  apply (c.2.2 s m.1).trans
  apply Iff.trans _ ((h.toPanel.edge j).symm.trans (h.symmetric z x))
  exact ⟨fun ⟨_,t,b⟩ => (p.full_rays r pr).single t mult ▸ b,fun b => ⟨_,mult,b⟩⟩

theorem probe_rows_equal (h : ReciprocalPanel Q e f i) (same : Same Q k x y)
    (hp : Pairing Q e f x k u) (hq : Pairing Q e f y k v) : u=v := by
  obtain ⟨_,p,r,_⟩ := h.toPanel
  obtain ⟨_,ho⟩ := r.origin
  apply p.grid.strip_eq _ (gram_axis hq) ho (p.on_axis (gram_axis hp) ho)
  intro a ha
  obtain ⟨z,m,hz⟩ := probe_multiple h k ha
  exact (probe_test h m hq).trans ((same z hz).symm.trans (probe_test h m hp).symm)


variable (h : ReciprocalPanel Q e f i)
include h

theorem vertical_axis (ho : Origin Q o) (gg : Grid Q e f o t g) (nt : ¬ Origin Q t)
    (gz : Grid Q e f a b z) (rad : Radial Q g z) : a=o := by
  obtain ⟨_,p,_,proj⟩ := h.toPanel
  apply p.zero_unique _ ho
  intro v hit
  obtain ⟨_,_,_,_,height⟩ := proj _ _ _ _ gz (fun pair => pair.1 _ hit) (zero_axis ho)
  have zero := p.on_axis (zero_axis (e:=e) ho) ho
  have hz := height _ _ _ gz zero (.inr (fun ⟨_,edge,_⟩ => ho _ edge))
  exact nt (((hz.trans (height _ _ _ gz gg rad).symm)) ▸ ho)


theorem mul_zero (rx : Radial Q e x) (ho : Origin Q o) : Times Q e f x o o :=
  ⟨x,e,h.moves.on_axis rx ho,h.moves.on_axis (.inl rfl) ho,rx⟩

omit h in
private theorem radial_reverse (rad : Radial Q k l) : Radial Q l k :=
  rad.elim (fun eq => .inl eq.symm) (fun ne => .inr (fun ⟨w,g,j⟩ => ne ⟨w,j,g⟩))

theorem probe_scale (nk : ¬ Origin Q k) (rad : Radial Q k l) : ∃ s, Scale Q e f s k l := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨a,b,gk⟩ := p.grid.cover k
  obtain ⟨c,d,gl⟩ := p.grid.cover l
  rcases p.axis_split r gk.1 (zero_axis ho) with eq|ne
  · subst a
    have nb : ¬ Origin Q b := by
      intro zero
      exact nk ((p.grid.strip _ _ _ zero gk).symm ▸ ho)
    have first := vertical_axis h ho gk nb gl rad
    subst c
    obtain ⟨s,rs,m,_⟩ := p.divide pr gk.2.1 nb gl.2.1
    have zero := h.mul_zero rs ho
    exact ⟨s,rs,o,b,o,d,gk,zero,h.drawing_comm m,gl⟩
  · have na : ¬ Origin Q a := fun zero => ne (p.zero_unique zero ho)
    obtain ⟨s,rs,m,_⟩ := p.divide pr gk.1 na gl.1
    obtain ⟨z,⟨_,_,_,j,t,gk',ma,mb,gz⟩,rz⟩ := probe_multiple h k rs
    obtain ⟨rfl,rfl⟩ := p.point_labels r gk gk'
    have first := (p.full_rays r pr).single ma (h.drawing_comm m)
    subst j
    obtain ⟨_,_,_,_,unique⟩ := pr _ _ _ _ gk (fun pair => na pair.1) gl.1
    have second : t=d := (unique _ _ _ gk gz (radial_reverse rz)).trans
      (unique _ _ _ gk gl (radial_reverse rad)).symm
    exact ⟨s,rs,a,b,c,d,gk,ma,second ▸ mb,gl⟩

theorem same_of_probe_rows (nk : ¬ Origin Q k)
    (hp : Pairing Q e f x k a) (hq : Pairing Q e f y k a) : Same Q k x y := by
  intro l rad
  obtain ⟨_,m⟩ := probe_scale h nk rad
  exact (probe_test h m hp).symm.trans (probe_test h m hq)

theorem probe_rows_iff (nk : ¬ Origin Q k)
    (hp : Pairing Q e f x k a) (hq : Pairing Q e f y k b) : Same Q k x y ↔ a=b :=
  ⟨fun same => probe_rows_equal h same hp hq,
    fun eq => same_of_probe_rows h nk hp (eq.symm ▸ hq)⟩

theorem same_translate (nk : ¬ Origin Q k) (sx : Same Q k x u) (sy : Same Q k y v)
    (az : AddPoint Q e f x y z) (aw : AddPoint Q e f u v w) : Same Q k z w := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,hx⟩ := p.pairing_exists r pr x k
  obtain ⟨_,hy⟩ := p.pairing_exists r pr y k
  obtain ⟨_,hz⟩ := p.pairing_exists r pr z k
  obtain ⟨_,hu⟩ := p.pairing_exists r pr u k
  obtain ⟨_,hv⟩ := p.pairing_exists r pr v k
  obtain ⟨_,hw⟩ := p.pairing_exists r pr w k
  obtain rfl := probe_rows_equal h sx hx hu
  obtain rfl := probe_rows_equal h sy hy hv
  exact (probe_rows_iff h nk hz hw).mpr (p.single ho
    (p.gram_add r pr h.no_box az hx hy hz) (p.gram_add r pr h.no_box aw hu hv hw))



theorem dilation (rx : Radial Q e x) :
    Dilation Q (fun y z => Scale Q e f x y z ∧ Radial Q y z) := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  refine ⟨fun y => h.probe_multiple y rx,fun m => m.2,?_⟩
  intro k a b u v nk same ma mb
  obtain ⟨_,ha⟩ := p.pairing_exists r pr a k
  obtain ⟨_,hb⟩ := p.pairing_exists r pr b k
  obtain ⟨_,hu⟩ := p.pairing_exists r pr u k
  obtain ⟨_,hv⟩ := p.pairing_exists r pr v k
  obtain rfl := h.probe_rows_equal same ha hb
  exact (h.probe_rows_iff nk hu hv).mpr ((p.full_rays r pr).single
    (p.gram_scale r pr h.no_box ma.1 ha hu) (p.gram_scale r pr h.no_box mb.1 hb hv))

theorem dilations (x : X) (rx : Radial Q e x) : ∃ T, Dilation Q T ∧ T e x := by
  obtain ⟨_,p,r,_⟩ := h.toPanel
  obtain ⟨o,ho⟩ := r.origin
  exact ⟨_,h.dilation rx,⟨rx,e,o,x,o,p.on_axis (.inl rfl) ho,
    p.times_one r rx,h.mul_zero rx ho,p.on_axis rx ho⟩,rx⟩

theorem probe_addition : ProbeSum Q (AddPoint Q e f) := by
  obtain ⟨_,p,r,_⟩ := h.toPanel
  exact ⟨p.point_add r,fun ho x => ⟨p.point_zero ho x,p.point_comm r (p.point_zero ho x)⟩,
    h.same_translate⟩

theorem subtract_probes (nk : ¬ Origin Q k) (sx : Same Q k x u) (sz : Same Q k z w)
    (az : AddPoint Q e f x y z) (aw : AddPoint Q e f u v w) : Same Q k y v := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,hx⟩ := p.pairing_exists r pr x k
  obtain ⟨_,hy⟩ := p.pairing_exists r pr y k
  obtain ⟨_,hz⟩ := p.pairing_exists r pr z k
  obtain ⟨_,hu⟩ := p.pairing_exists r pr u k
  obtain ⟨_,hv⟩ := p.pairing_exists r pr v k
  obtain ⟨_,hw⟩ := p.pairing_exists r pr w k
  obtain rfl := h.probe_rows_equal sx hx hu
  obtain rfl := h.probe_rows_equal sz hz hw
  exact (h.probe_rows_iff nk hy hv).mpr (p.cancel ho
    (p.gram_add r pr h.no_box az hx hy hz) (p.gram_add r pr h.no_box aw hu hv hw))

#print axioms probe_rows_iff
#print axioms probe_addition
#print axioms subtract_probes
#print axioms dilations
end ReciprocalPanel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed

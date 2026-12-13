import NativeFrameProbe
import NativeFrameCorner

/-! Along the radial of any non-origin point, all test points are
scalar multiples. Consequently equality of the pairing with the pole
is a complete test for Same, and is compatible with addition. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Pairing Same AddPoint)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f i k l x y z u v w a b : X}
variable (h : Three Q e f i)
include h

omit h in
private theorem radial_reverse (rad : Radial Q k l) : Radial Q l k :=
  rad.elim (fun eq => .inl eq.symm) (fun ne => .inr (fun ⟨w,g,j⟩ => ne ⟨w,j,g⟩))

theorem probe_scale (nk : ¬ Origin Q k) (rad : Radial Q k l) : ∃ s, Scale Q e f s k l := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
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
    have zero := (h.drawing_arithmetic.identities _ _ ho rs).2.2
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
  obtain ⟨_,p,r,pr,_⟩ := h.ground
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

#print axioms probe_scale
#print axioms same_of_probe_rows
#print axioms probe_rows_iff
#print axioms same_translate
end Concise.NativeIncidenceDiagram.LocalBook.Profile

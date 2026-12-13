import NativeFrameDilation

/-! Recover scale and the full pairing using only incidence and the first mark.
A compatible dilation carries the first axis to itself. The image of
the point (1,b) reads the action on height b. Any representative of the
output row is allowed, including at the identity dilation. -/
set_option genInjectivity false
set_option maxHeartbeats 3400000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Same Times Pairing)
open PencilMoves (zero_axis gram_axis)
variable {X : Type} {Q T : X → X → Prop} {e f i x y z a b c d u v : X}

def ProjectiveScale (Q : X → X → Prop) (e x y z : X) :=
  Radial Q e x ∧ ∃ T w, Dilation Q T ∧ T e x ∧ T y w ∧ SameRow Q w z

def ProjectivePairing (Q : X → X → Prop) (e x y z : X) :=
  Radial Q e z ∧ ∀ s v, ProjectiveScale Q e s y v → (Q z s ↔ Q x v)

variable (h : Three Q e f i)
include h

theorem Dilation.coordinates (m : Dilation Q T) (tx : T e x) (ty : T y z)
    (gy : Grid Q e f a b y) (gz : Grid Q e f c d z) :
    Times Q e f x a c ∧ Times Q e f x b d := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  have ne := p.unit_from_reflection r
  have nf : ¬ Origin Q f := by
    intro zero
    exact ne ((p.point_labels r (p.on_axis (zero_axis zero) zero)
      (p.mark_from_projection pr ne zero)).2 ▸ zero)
  have gf := p.mark_from_projection pr ne ho
  have rx := m.ray tx
  constructor
  · obtain ⟨u,tu⟩ := m.total a
    obtain ⟨_,_,gu⟩ := p.grid.cover u
    have low := (height_test h ho gf ne (p.on_axis (.inl rfl) ho) (p.on_axis gy.1 ho)).mpr rfl
    obtain rfl := height_equal_all h ho gf gu (p.on_axis rx ho)
      (fun t ht => (m.compatible nf low tx tu t ht).symm)
    have same := m.compatible ne gy.2.2.1 tu ty
    obtain rfl := probe_rows_equal h same (pair_first h gu) (pair_first h gz)
    exact m.product h tx gy.1 gz.1 (p.grid.strip _ _ _ ho gu ▸ tu)
  · obtain ⟨k,gk⟩ := p.make e b (.inl rfl) gy.2.1
    obtain ⟨w,tw⟩ := m.total k
    obtain ⟨_,_,gw⟩ := p.grid.cover w
    have same := m.compatible ne gk.2.2.1 tx tw
    obtain rfl := first_label h gw same rx
    have high := (height_test h ho gf ne gk gy).mpr rfl
    obtain rfl := height_equal_all h ho gf gw gz (m.compatible nf high tw ty)
    exact ⟨w,k,gw,gk,m.ray tw⟩

theorem Dilation.scale (m : Dilation Q T) (tx : T e x) (ty : T y u) (same : SameRow Q u z) :
    Scale Q e f x y z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,_,gy⟩ := p.grid.cover y
  obtain ⟨_,_,gu⟩ := p.grid.cover u
  obtain ⟨_,_,gz⟩ := p.grid.cover z
  obtain ⟨rfl,rfl⟩ := (p.row_labels r pr h.no_box gu gz).mp same
  obtain ⟨ma,mb⟩ := m.coordinates h tx ty gy gu
  exact ⟨m.ray tx,_,_,_,_,gy,ma,mb,gz⟩

theorem projective_scale (x y z : X) : ProjectiveScale Q e x y z ↔ Scale Q e f x y z := by
  constructor
  · rintro ⟨_,_,_,m,tx,ty,same⟩
    exact m.scale h tx ty same
  · rintro ⟨rx,_,_,_,_,gy,ma,mb,gz⟩
    obtain ⟨_,p,r,pr,_⟩ := h.ground
    obtain ⟨o,ho⟩ := r.origin
    have zero := (h.drawing_arithmetic.identities o x ho rx).2.2
    have m := scale_dilation h rx
    obtain ⟨w,⟨_,_,_,_,_,gy',ma',mb',gw⟩,ray⟩ := probe_multiple h y rx
    obtain ⟨rfl,rfl⟩ := p.point_labels r gy gy'
    have rays := p.full_rays r pr
    exact ⟨rx,_,w,m,
      ⟨⟨rx,e,o,x,o,p.on_axis (.inl rfl) ho,p.times_one r rx,zero,p.on_axis rx ho⟩,rx⟩,
      ⟨⟨rx,_,_,_,_,gy,ma',mb',gw⟩,ray⟩,
      (p.row_labels r pr h.no_box gw gz).mpr ⟨rays.single ma' ma,rays.single mb' mb⟩⟩

theorem projective_pairing (x y z : X) : ProjectivePairing Q e x y z ↔ Pairing Q e f x y z := by
  constructor
  · rintro ⟨rz,test⟩
    obtain ⟨_,p,r,pr,_⟩ := h.ground
    obtain ⟨_,ho⟩ := r.origin
    obtain ⟨u,pair⟩ := p.pairing_exists r pr x y
    have eq : u=z := by
      apply p.grid.strip_eq _ rz ho (p.on_axis (gram_axis pair) ho)
      intro s rs
      obtain ⟨v,m,_⟩ := probe_multiple h y rs
      exact (test s v ((projective_scale h _ _ _).mpr m)).trans (probe_test h m pair).symm
    exact eq ▸ pair
  · exact fun pair => ⟨gram_axis pair,fun _ _ m => probe_test h ((projective_scale h _ _ _).mp m) pair⟩

#print axioms ProjectiveScale
#print axioms ProjectivePairing
#print axioms Dilation.coordinates
#print axioms Dilation.scale
#print axioms projective_scale
#print axioms projective_pairing
end Concise.NativeIncidenceDiagram.LocalBook.Profile

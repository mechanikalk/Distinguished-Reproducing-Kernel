import FrameUnit

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.EventFrame
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
variable {F X : Type} [Fld F] {G : X → X → F} {q : X → X} {u v x y : X} {a b c t : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {K : X → X → X → Prop} {e f o : X}

open NativeIncidencePlane (Origin Radial Same)
variable {P : X → X → Prop} {k w z : X}

theorem coordinate_factor (her : ∀ x y, (G x y)†=G y x)
    (unit : G e e=𝟙) (nz : G u u≠𝟘)
    (rows : ∀ x y, G u u*G x y = G x u*G u y + G x w*G w y) :
    ∃ c : F, G u u*(c*c†)=𝟙 := by
  obtain ⟨d,hd⟩ := Fld.pyth (G e u) (G e w)
  change d*d†=G e u*(G e u)† + G e w*(G e w)† at hd
  rw [her,her,←rows,unit,mul1] at hd
  have nd : d ≠ 𝟘 := fun eq => nz (hd.symm.trans (by rw [eq,zero_mul]))
  refine ⟨Fld.inv d,?_⟩
  rw [←hd]
  have conj := congrArg Fld.conj (mulI nd)
  rw [cjM,cj1] at conj
  calc
    _ = (d*Fld.inv d)*(d†*(Fld.inv d)†) := by fring
    _ = 𝟙 := by rw [mulI nd,conj,mul1]

theorem frame_onto (her : ∀ x y, (G x y)†=G y x)
    (span : RowSpan G) (orth : G w u=𝟘)
    (size : G w w=G u u) (normal : G u u*(c*c†)=𝟙)
    (p : Pt F) :
    ∃ x : X, (G x u*c,G x w*c)=p := by
  have flip : G u w=𝟘 := by rw [←her w u,orth,cj0]
  have cancel (j : F) : j*c†*G u u*c=j := by
    calc
      _ = j*(G u u*(c*c†)) := by fring
      _ = _ := by rw [normal,mul1]
  obtain ⟨x,pick⟩ := span u w (p.1*c†) (p.2*c†)
  exact ⟨x,pair_eq (by rw [pick,orth,mul_zero,add0,cancel])
    (by rw [pick,flip,mul_zero,zero_add,size,cancel])⟩

theorem frame_gram (her : ∀ x y, (G x y)†=G y x)
    (normal : G u u*(c*c†)=𝟙)
    (rows : ∀ x y, G u u*G x y = G x u*G u y + G x w*G w y) (x y : X) :
    h (G x u*c,G x w*c) (G y u*c,G y w*c)=G x y := by
  unfold h
  dsimp only
  rw [cjM,cjM,her,her]
  calc
    _ = (G x u*G u y + G x w*G w y)*(c*c†) := by fring
    _ = G x y*(G u u*(c*c†)) := by rw [←rows]; fring
    _ = _ := by rw [normal,mul1]

theorem coordinate_rows (r : ReturnsAt K e f o)
    (link : ∀ x y, K x y o ↔ G x y= -𝟙)
    {b : X → Pt F} (gram : ∀ x y, h (b x) (b y)=G x y)
    (x y : X) : b x=b y ↔ SameRow (Links K) x y := by
  constructor
  · intro eq z
    have read (a) := (RayCycle.compact_link r (x:=a) (y:=z)).symm.trans (link a z)
    have val : G x z=G y z := by rw [←gram,←gram y z,eq]
    exact (read x).trans ((iff_of_eq (congrArg (fun d => d= -𝟙) val)).trans (read y).symm)
  intro same
  rcases decP (b x) (b y) with eq|ne
  · exact eq
  exact (r.thin same (fun h0 => ne (congrArg b h0))).elim

#print axioms coordinate_factor
#print axioms frame_onto
#print axioms frame_gram
#print axioms coordinate_rows
end Concise.FieldModel.EventFrame

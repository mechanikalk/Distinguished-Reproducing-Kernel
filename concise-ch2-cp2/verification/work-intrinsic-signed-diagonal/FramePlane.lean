import FrameLine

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

/-- A returning table supplies the two distinguishable neighbours.
    The scalar correction would collapse their columns. -/
theorem return_balance (r : ReturnsAt K e f o)
    (link : ∀ x y, K x y o ↔ G x y= -𝟙)
    (her : ∀ x y, (G x y)† = G y x) (gen : Generated G q u v)
    (iso : ∀ x y, G (q x) (q y)=G x y) (nz : G u u ≠ 𝟘) :
    G u v + -G v u=𝟘 := by
  rcases Fld.dec (G u v + -G v u) 𝟘 with z|nt
  · exact z
  exfalso
  have line := shifted_line her gen iso nz rfl nt
  have cells (x y) := (RayCycle.compact_link r (x:=x) (y:=y)).symm.trans (link x y)
  apply r.active
  intro y live
  obtain ⟨a,b,ne,ha,hb⟩ := r.source.1.two_neighbors r.source.self_read e ⟨y,live⟩
  apply r.thin _ ne
  intro c
  have eq := coincident_contacts nz line ((cells _ _).mp ha) ((cells _ _).mp hb) c
  have both : Links K c a ↔ Links K c b :=
    (cells _ _).trans ((iff_of_eq (congrArg (fun d => d= -𝟙) eq)).trans (cells _ _).symm)
  exact ⟨fun i => links_swap (both.mp (links_swap i)),fun i => links_swap (both.mpr (links_swap i))⟩

theorem balanced_rows (her : ∀ x y, (G x y)† = G y x) (gen : Generated G q u v)
    (iso : ∀ x y, G (q x) (q y)=G x y) (z : G u v + -G v u=𝟘) :
    G (q u) u=𝟘 ∧ (∀ x, G (q x) u= -G x (q u)) ∧
    (∀ x, G (q x) (q u)=G x u) ∧
    (∀ x y, G u u * G x y = G x u * G u y + G x (q u) * G (q u) y) := by
  refine ⟨by rw [shift_anchor gen,z,mul_zero,zero_mul],
    fun x => pair_transpose her gen x u,fun x => iso x u,?_⟩
  intro x y
  have h0 := block_formula her gen z (q x) y
  rw [event_square her gen iso,pair_transpose her gen x u,iso,zero_mul,add0] at h0
  apply neg_inj
  refine Eq.trans (mul_neg _ _).symm (h0.trans ?_)
  fring

theorem anchor_nonzero (r : ReturnsAt K e f o)
    (link : ∀ x y, K x y o ↔ G x y= -𝟙)
    (her : ∀ x y, (G x y)† = G y x) (gen : Generated G q u v)
    (iso : ∀ x y, G (q x) (q y)=G x y)
    (null : G u u=𝟘 → ∀ y, G u y=𝟘) : G u u ≠ 𝟘 := by
  intro z
  have l := null z
  have col (x : X) : G x u = 𝟘 := by rw [←her u x,l,cj0]
  apply r.active
  intro y live
  have bad := (link e y).mp ((RayCycle.compact_link r).mpr live)
  rw [←iso,gen,l,l,col,col] at bad
  exact neg_one_ne_zero (bad.symm.trans (by fring))

#print axioms return_balance
#print axioms balanced_rows
#print axioms anchor_nonzero
end Concise.FieldModel.EventFrame

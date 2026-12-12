import NativePolarCrossing

/-! The marked sum agrees with the frame-independent parallelogram
construction. An auxiliary direction is needed only when a test
annihilating the first summand also annihilates the second. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial Pairing Grid Plus Times Conjugate AddPoint)
open NativeJointOperatorScalarsCore (PointGroup)
open PencilMoves (product_axis zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c d k t : X} {G : PointGroup X}
namespace PolarEvaluation
variable (h : PolarEvaluation Q e f i G)
local notation "P" => h.val
local notation "O" => G.zero
local notation "m" => G.neg e
local notation "p" => h.moves
local notation "r" => h.mirror
local notation "s" => h.project
local notation "B" => h.no_box
local notation "g" => h.group
include h

theorem off_ray (nx : x≠O) (hx : P x k=O) (hy : P y k≠O) : ¬ Radial Q x y := by
  obtain ⟨j,hj,hz,_⟩ := h.tune hy h.unit_data.1
  intro hr
  exact (h.normal_iff nx).mpr (hz _ hx) y hr ((h.edge _ _).mpr hj)

theorem sum_para (hn : ¬ Radial Q x y) : Parallelogram Q x y (G.add x y) :=
  ⟨hn,h.shift x y,G.add_comm y x ▸ h.shift y x⟩

theorem para_sum (a : Parallelogram Q x y z) : z=G.add x y := by
  have q := h.sum_para a.1
  exact h.crossing a.1 (fun _ k => (a.2.1 _ k).symm.trans (q.2.1 _ k))
    (fun _ k => (a.2.2 _ k).symm.trans (q.2.2 _ k))

theorem translate (x y z : X) : Translate Q x y z ↔ z=G.add x y := by
  constructor
  · rintro (⟨hx,rfl⟩|⟨hy,rfl⟩|a|⟨d,t,w,ht,hw,hx,hd⟩)
    · rw [(h.group.1 _).mp hx,G.zero_add]
    · rw [(h.group.1 _).mp hy,G.add_zero]
    · exact h.para_sum a
    · have eq : w=G.add d (G.add x y) := by
        rw [h.para_sum hw,h.para_sum ht,G.add_comm x d,G.add_assoc]
      rw [eq] at hd
      exact h.crossing ht.1 (fun _ k => (hx _ k).symm.trans (h.shift x y _ k))
        (fun _ k => (hd _ k).trans (h.shift d (G.add x y) _ k).symm)
  · rintro rfl
    by_cases nx : x=O
    · exact .inl ⟨(h.group.1 _).mpr nx,by rw [nx,G.zero_add]⟩
    right
    by_cases ny : y=O
    · exact .inl ⟨(h.group.1 _).mpr ny,by rw [ny,G.add_zero]⟩
    right
    obtain ⟨d,nd⟩ := h.independent nx
    obtain ⟨k,hx,hd⟩ := h.separate nd
    by_cases hy : P y k=O
    · have nz : P (G.add x d) k≠O := by rw [h.plus_left,hx,G.zero_add]; exact hd
      have n : ¬ Radial Q (G.add x d) y := by
        intro t
        exact h.off_ray ny hy nz (t.elim (fun eq => .inl eq.symm)
          (fun bad => .inr (fun ⟨_,a,b⟩ => bad ⟨_,b,a⟩)))
      refine .inr ⟨d,_,_,h.sum_para nd,h.sum_para n,h.shift x y,?_⟩
      rw [G.add_comm x d,G.add_assoc]
      exact h.shift d _
    · exact .inl (h.sum_para (h.off_ray nx hx hy))

#print axioms translate
end PolarEvaluation
namespace PencilMoves
variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)
include p r pr

theorem translate_group (hb : ¬ Box Q) (q : GridGroup Q e f G) : PolarGroup Q G := by
  let h : PolarEvaluation Q e f i G := ⟨p,r,pr,hb,q,
    fun x k => Classical.choose (p.pairing_exists r pr x k),
    fun x k => Classical.choose_spec (p.pairing_exists r pr x k)⟩
  exact ⟨q.1,h.translate⟩

theorem grid_translate (hb : ¬ Box Q) (x y z : X) :
    AddPoint Q e f x y z ↔ Translate Q x y z := by
  obtain ⟨_,q,_⟩ := p.point_group r pr hb
  exact (q.2 _ _ _).trans ((p.translate_group r pr hb q).2 _ _ _).symm

theorem direct_operators (hb : ¬ Box Q) :
    ∃ G J K, PolarOperators Q e f G J K := by
  obtain ⟨G,J,K,q,t,u⟩ := p.point_operators r pr hb
  exact ⟨G,J,K,p.translate_group r pr hb q,t,u⟩

#print axioms translate_group
#print axioms grid_translate
#print axioms direct_operators
end PencilMoves
end Concise.NativeIncidenceDiagram

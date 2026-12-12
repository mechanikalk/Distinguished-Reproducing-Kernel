import NativePolarDiagonal
import NativePolarFourDirections

/-! Deleting a single unordered incident pair can preserve every
Gaussian test, both origin conditions, and the four pencil checks.
The missing limit rules out every coordinate realization. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram
open NativeSelection NativeCompletedScalarAlgebra
open NativeRelationSelection (orthogonal)
open NativeCauchyScalars (embed)
open NativeIncidencePlane (Origin origin_iff)

private theorem no_proper_plane {Q : Vec 2 → Vec 2 → Prop} (hp : Plane Q)
    (hs : ∀ x y, Q x y → orthogonal x y) (a b : Vec 2)
    (hab : orthogonal a b) (hmiss : ¬ Q a b) : ¬ Realizable Q := by
  rintro ⟨m,⟨l⟩⟩
  obtain rfl := (plane_iff m).mp (l.plane.mpr hp)
  have real := (identityRelabel (@orthogonal 2)).polarLimits
  have hz : l.send (zeroVec 2)=zeroVec 2 := by
    obtain ⟨w,hw⟩ := l.onto (zeroVec 2)
    have h : Origin (@orthogonal 2) w :=
      fun z h => real.row _ (hw ▸ hs _ _ ((l.respects _ _).mp h))
    have he : w=zeroVec 2 := ((origin_iff _).mp h).trans (vec_ext _ _ rfl rfl)
    exact he ▸ hw
  have hcarry (x y : Vec 2) (h : orthogonal x y) :=
    hs _ _ ((l.respects x y).mp h)
  have hr := saturated (Q := orthogonal) l.send l.inj real.noBox
    (by rw [hz]; exact real.column) (by rw [hz]; exact real.row) hcarry
  obtain ⟨x,rfl⟩ := l.onto a
  obtain ⟨y,rfl⟩ := l.onto b
  exact hmiss ((l.respects _ _).mp ((hr x y).mp hab))

theorem polar_passage_omission :
    ∃ (Q : Vec 2 → Vec 2 → Prop) (x y : Vec 2), x≠y ∧ orthogonal x y ∧
      (∀ a b, Q a b ↔ orthogonal a b ∧ ¬(a=x ∧ b=y) ∧ ¬(a=y ∧ b=x)) ∧
      GaussianEdges Q ∧ Plane Q ∧ (∀ z, ¬ Q z (zeroVec 2)) ∧ (∀ z, ¬ Q (zeroVec 2) z) ∧
      UniqueHits Q id ∧ TwoHits Q id ∧ ¬ PolarPassage Q ∧ ¬ Realizable Q := by
  obtain ⟨α,hα⟩ := outside_gaussians
  let x := vec α 1
  let y := vec 0 (-1)
  let Q := fun a b : Vec 2 => orthogonal a b ∧ ¬(a=x ∧ b=y) ∧ ¬(a=y ∧ b=x)
  let l := identityRelabel (@orthogonal 2)
  have hl := l.polarLimits
  have hz : α≠0 := hα 0
  have hxy : x≠y := fun h => hz (congrFun h 0)
  have hi : orthogonal x y := by
    unfold orthogonal
    rw [overlap_two]
    change 1+(α*star 0+1*star (-1))=0
    rw [star_zero,star_neg,star_one]
    grind only
  have hm : ¬ Q x y := fun h => h.2.1 ⟨rfl,rfl⟩
  have edge : GaussianEdges Q := fun a _ c _ h =>
    ⟨h,fun e => hα a (congrFun e.1.symm 0),fun e => hα c (congrFun e.2.symm 0)⟩
  have py (t a) : pencilPoint t a≠y := by
    intro he
    have ha : a=0 := congrFun he 0
    have hb : a*star t= -1 := congrFun he 1
    exact zero_ne_one (by grind only)
  have px (t a) (ht : threeDirections t) : pencilPoint t a≠x := by
    intro he
    have ha : a=α := congrFun he 0
    have hb : a*star t=1 := congrFun he 1
    obtain ⟨r,hr⟩ : ∃ r, star t=embed r := by
      rcases ht with rfl|rfl|rfl
      · exact ⟨0,star_zero⟩
      · exact ⟨1,star_one⟩
      · exact ⟨NativeGaussianRational.star 2,rfl⟩
    have hn : star t≠0 := by intro hh; exact zero_ne_one (by grind only)
    have heq : a=(star t)⁻¹ :=
      NativeCauchyScalarInverse.inverse_unique _ _ hn (show star t*a=1 by grind only)
    exact hα (r⁻¹) (by rw [← ha,heq,hr,NativeCauchyScalars.embed_inverse])
  have lift (z : Vec 2) (t a) (ht : threeDirections t) (he : orthogonal z (pencilPoint t a)) :
      Q z (pencilPoint t a) :=
    ⟨he,fun h => py _ _ h.2,fun h => px _ _ ht h.2⟩
  have plane : Plane Q := by
    constructor
    · refine ⟨vec 1 0,vec 1 1,pencilPoint 0 (-1),fun h => zero_ne_one (congrFun h 1),
        lift _ _ _ (.inl rfl) ?_,lift _ _ _ (.inl rfl) ?_⟩
      all_goals
        unfold orthogonal
        rw [overlap_two]
        change 1+(1*star (-1)+_*star (-1*star 0))=0
        rw [star_neg,star_one,star_zero,star_mul,star_zero]
        grind only
    · rintro ⟨a,b,c,d,h,g,u,v,w,t⟩
      exact hl.noBox ⟨a,b,c,d,h,g,u.1,v.1,w.1,t.1⟩
  refine ⟨Q,x,y,hxy,hi,fun _ _ => Iff.rfl,edge,plane,fun z h => hl.column z h.1,
    fun z h => hl.row z h.1,fun z t ht a b ha hb => l.uniqueHits z t ht a b ha.1 hb.1,?_,
    fun h => hm (polar_extend edge h x y hi),no_proper_plane plane (fun _ _ h => h.1) _ _ hi hm⟩
  intro z h
  obtain ⟨t,u,ht,hu,htu,a,b,ha,hb⟩ := l.twoHits z h
  exact ⟨t,u,ht,hu,htu,a,b,lift _ _ _ ht ha,lift _ _ _ hu hb⟩

#print axioms polar_passage_omission
end Concise.NativeIncidenceDiagram

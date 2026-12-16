import NativeIncidenceDiagram

/-! Sharp thresholds for the three incidence diagrams in the compact
chart. The box obstruction in dimension two uses uniqueness of the
intersection determined by a pair of independent rows. -/
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidenceDiagram
open NativeCompletedScalarAlgebra NativeSelection
open NativeRelationSelection (orthogonal)
open NativeIncidencePlane (radial_iff)

theorem edge_iff (m : Nat) : Edge (@orthogonal m) ↔ m≠0 := by
  cases m with
  | zero =>
    constructor
    · rintro ⟨x,y,h⟩
      change 1+(0 : Scalar)=0 at h
      exact False.elim (zero_ne_one (by grind only))
    · exact fun h => False.elim (h rfl)
  | succ n =>
    refine ⟨fun _ => Nat.succ_ne_zero n,fun _ => ⟨fun _ => -1,axis 0 1,?_⟩⟩
    unfold orthogonal
    rw [overlap_axis,star_one]
    grind only

private theorem fork_one : ¬ Fork (@orthogonal 1) := by
  rintro ⟨x,y,z,hne,hx,hy⟩
  change 1+(x 0*star (z 0)+0)=0 at hx
  change 1+(y 0*star (z 0)+0)=0 at hy
  apply hne
  funext i
  obtain rfl : i=0 := by omega
  grind only

theorem fork_iff (m : Nat) : Fork (@orthogonal m) ↔ 2≤m := by
  constructor
  · intro hf
    have hn := (edge_iff m).mp (fork_edge hf)
    by_cases hm : m=1
    · subst m
      exact False.elim (fork_one hf)
    · omega
  · intro hm
    let i : Fin m := ⟨0,by omega⟩
    let j : Fin m := ⟨1,by omega⟩
    have hj : j≠i := fun h => Nat.one_ne_zero (congrArg Fin.val h)
    refine ⟨axis i (-1),fun _ => -1,axis i 1,?_,?_,?_⟩
    · intro h
      have he := congrFun h j
      change axis i (-1) j= -1 at he
      rw [axis,if_neg hj] at he
      exact zero_ne_one (by grind only)
    · unfold orthogonal
      rw [overlap_axis,star_one,axis,if_pos rfl]
      grind only
    · unfold orthogonal
      rw [overlap_axis,star_one]
      grind only

private theorem box_two : ¬ Box (@orthogonal 2) := by
  rintro ⟨x,y,z,w,hxy,hzw,hxz,hyz,hxw,hyw⟩
  have hd : x 0*y 1-x 1*y 0≠0 := by
    intro h
    have hr := (radial_iff x y).mpr (by grind only)
    exact (hr.resolve_left hxy) ⟨z,hxz,hyz⟩
  unfold orthogonal at hxz hyz hxw hyw
  rw [overlap_two] at hxz hyz hxw hyw
  have cancel (a b : Scalar) (h : (x 0*y 1-x 1*y 0)*(star a-star b)=0) : a=b := by
    have he := ((mul_eq_zero_iff _ _).mp h).resolve_left hd
    have hs : star a=star b := by grind only
    exact (star_involutive a).symm.trans ((congrArg star hs).trans (star_involutive b))
  apply hzw
  exact vec_ext z w (cancel _ _ (by grind only)) (cancel _ _ (by grind only))

private theorem box_three_more (n : Nat) : Box (@orthogonal (n+3)) := by
  have join (a b : Scalar) : orthogonal (triple n (-1) a 0) (triple n 1 0 b) := by
    unfold orthogonal
    rw [triple_overlap]
    change 1+((-1 : Scalar)*star 1+a*star 0+0*star b)=0
    rw [star_one,star_zero]
    grind only
  exact ⟨triple n (-1) 0 0,triple n (-1) 1 0,triple n 1 0 0,triple n 1 0 1,
    fun h => zero_ne_one (congrFun h (Fin.succ 0)),
    fun h => zero_ne_one (congrFun h (Fin.succ (Fin.succ 0))),
    join 0 0,join 1 0,join 0 1,join 1 1⟩

theorem box_iff (m : Nat) : Box (@orthogonal m) ↔ 3≤m := by
  constructor
  · intro hb
    have hf := (fork_iff m).mp (box_fork hb)
    by_cases hm : m=2
    · subst m
      exact False.elim (box_two hb)
    · omega
  · intro hm
    obtain ⟨n,rfl⟩ : ∃ n, m=n+3 := ⟨m-3,by omega⟩
    exact box_three_more n

end Concise.NativeIncidenceDiagram

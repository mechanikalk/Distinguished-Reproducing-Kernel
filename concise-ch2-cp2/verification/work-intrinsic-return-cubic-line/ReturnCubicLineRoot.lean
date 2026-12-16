import ReturnCubicLineRootTrial


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.FieldModel Concise.FieldModel.Base
open Concise.FieldModel.Ordered

variable {F : Type} [Base F]

/-- Build the trial roots by evaluating the reconstruction formula on
    the finite list of possible traces for a chosen norm. -/
def cu_root_list (c : F → F → F → Nat × (Nat → F)) (x : F × F × F) (n : F) :
    Nat × (Nat → F × F × F) :=
  let u := cu_root_trace x
  let v := cu_root_second x
  let q := c (cu_root_a u) (cu_root_b n) (cu_root_c u v)
  (q.1,fun i => cu_root_trial x n (q.2 i))

/-- If x is a square, one candidate squares to x, whichever of the two
    possible signs the norm square-root routine supplied. -/
theorem cu_root_member (h : cb_missing F) (c : F → F → F → Nat × (Nat → F))
    (hc : cu_root_cover c) (x : F × F × F) (n : F) (hn : n*n = cu_norm x)
    (y : F × F × F) (hy : cu_mul y y = x) :
    ∃ i, i ≤ (cu_root_list c x n).1 ∧
      cu_mul ((cu_root_list c x n).2 i) ((cu_root_list c x n).2 i) = x := by
  obtain ⟨w,ww,nw⟩ := cu_root_sign x y n hy hn
  rw [← ww,← nw]
  obtain ⟨i,hi,e⟩ := hc _ _ _ _ (cu_root_quartic w)
  refine ⟨i,hi,?_⟩
  dsimp only [cu_root_list]
  rw [e]
  exact cu_root_recover h w

theorem cu_root_fast (x : F × F × F) (n : F) (hn : n*n = cu_norm x)
    (sc : x = cu_scalar x.1) :
    cu_mul (cu_scalar (n*Base.inv x.1)) (cu_scalar (n*Base.inv x.1)) = x := by
  have eq := hn.trans ((congrArg cu_norm sc).trans (cu_norm_scalar x.1))
  rw [cu_scalar_mul,cu_root_scalar _ _ eq]
  exact sc.symm

/-- Decide squares in the cubic extension. A nonsquare norm is an
    immediate obstruction. Rational inputs bypass the quartic search. -/
def cu_root_find [Roots F] (h : cb_missing F) (c : F → F → F → Nat × (Nat → F))
    (hc : cu_root_cover c) (x : F × F × F) :
    {y : F × F × F // cu_mul y y = x} ⊕ PLift (∀ y, cu_mul y y ≠ x) :=
  match Roots.find (cu_norm x) with
  | .inr bad => .inr ⟨fun y hy => bad.down (cu_norm y)
      ((cu_norm_mul y y).symm.trans (congrArg cu_norm hy))⟩
  | .inl ⟨n,hn⟩ =>
    match cu_root_equal x (cu_scalar x.1) with
    | .isTrue sc => .inl ⟨_,cu_root_fast x n hn sc⟩
    | .isFalse _ =>
      let q := cu_root_list c x n
      match cu_root_scan (fun i => cu_mul (q.2 i) (q.2 i) = x)
          (fun _ => cu_root_equal _ _) q.1 with
      | .inl ⟨i,hi⟩ => .inl ⟨q.2 i,hi⟩
      | .inr fail => .inr ⟨fun y hy =>
          (cu_root_member h c hc x n hn y hy).elim
            (fun i hi => fail.down i hi.1 hi.2)⟩

#print axioms cu_root_list
#print axioms cu_root_member
#print axioms cu_root_fast
#print axioms cu_root_find
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

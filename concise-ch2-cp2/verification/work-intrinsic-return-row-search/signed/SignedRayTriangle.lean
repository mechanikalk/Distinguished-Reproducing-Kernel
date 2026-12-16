import SignedRayGrid

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

local notation "RayPt" => (Bool × Bool)

/-- The three live points form a triangle. Its blank row, slide and
    both comparison moves coexist with a collapsed choice of direction.
    All computations use just the two constructors of Bool. -/
theorem hs_ray_triangle :
    ∃ (Q : RayPt → RayPt → Prop) (e o : RayPt) (N : RayPt → RayPt → Prop),
      hs_ray_frame Q e o e Eq N ∧ (∃ x, Q x e) ∧
      (∀ x y, Aligned Q x y → ¬ Q x y) := by
  let o : RayPt := (false,false)
  let e : RayPt := (true,false)
  let b (x y : RayPt) := Bool.xor (x.1 && y.2) (x.2 && y.1)
  let Q (x y : RayPt) := b x y = true
  let n (x : RayPt) := (!x.1,x.2)
  let N (x y : RayPt) := n x = y
  have sym : ∀ x y, Q x y → Q y x := by
    rintro ⟨p,q⟩ ⟨r,s⟩
    cases p <;> cases q <;> cases r <;> cases s <;> exact fun h => h
  have zero : Origin Q o := by
    rintro ⟨p,q⟩
    cases p <;> cases q <;> exact fun h => Bool.noConfusion h
  have live : Q (false,true) e := rfl
  have ne : e ≠ o := fun h => Bool.noConfusion (congrArg Prod.fst h)
  have loop : ∀ x, ¬ Q x x := by
    rintro ⟨p,q⟩
    cases p <;> cases q <;> exact fun h => Bool.noConfusion h
  have cut : ∀ x y, x = o ∨ y = o ∨ x = y ∨ (Q x y ∧ ∃ k, Q x k ∧ Q y k) := by
    rintro ⟨p,q⟩ ⟨r,s⟩
    cases p <;> cases q <;> cases r <;> cases s <;>
      first
      | exact .inl rfl
      | exact .inr (.inl rfl)
      | exact .inr (.inr (.inl rfl))
      | exact .inr (.inr (.inr ⟨rfl,e,rfl,rfl⟩))
      | exact .inr (.inr (.inr ⟨rfl,(false,true),rfl,rfl⟩))
      | exact .inr (.inr (.inr ⟨rfl,(true,true),rfl,rfl⟩))
  have line : ∀ {x y}, Aligned Q x y → x = o ∨ y = o ∨ x = y := by
    intro x y al
    rcases cut x y with xo|yo|xy|⟨hit,k,xk,yk⟩
    · exact .inl xo
    · exact .inr (.inl yo)
    · exact .inr (.inr xy)
    exact (loop y ((ge_touch al xk yk y).mp hit)).elim
  have empty : ∀ x y, Aligned Q x y → ¬ Q x y := by
    intro x y al hit
    rcases line al with xo|yo|xy
    · exact zero y (xo ▸ hit)
    · exact zero x (yo ▸ sym x y hit)
    exact loop y (xy ▸ hit)
  have rot : hs_perp_motion Q Eq := by
    refine ⟨⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,?_⟩,?_⟩
    · rintro _ _ _ _ rfl rfl
      exact Iff.rfl
    rintro x _ rfl y yx
    exact empty y x yx
  have flip : ∀ x k, b (n x) k = Bool.xor k.2 (b x k) := by
    rintro ⟨p,q⟩ ⟨r,s⟩
    cases p <;> cases q <;> cases r <;> cases s <;> rfl
  have twice : ∀ x, n (n x) = x := by
    rintro ⟨p,q⟩
    cases p <;> rfl
  have bit (p q : Bool) : (p = true ↔ q = true) ↔ p = q := by
    refine ⟨?_,fun h => by cases h; exact Iff.rfl⟩
    intro h
    cases p <;> cases q
    · rfl
    · exact h.mpr rfl
    · exact (h.mp rfl).symm
    rfl
  have toggle (p q : Bool) : Bool.xor p (Bool.xor p q) = q := by
    cases p <;> cases q <;> rfl
  have equal (x y t : RayPt) : (Q x t ↔ Q y t) ↔ (Q (n x) t ↔ Q (n y) t) := by
    apply Iff.trans (bit _ _)
    apply Iff.trans _ (bit _ _).symm
    constructor
    · intro h
      exact (flip x t).trans ((congrArg (Bool.xor t.2) h).trans (flip y t).symm)
    intro h
    have eq := (flip x t).symm.trans (h.trans (flip y t))
    exact (toggle _ _).symm.trans ((congrArg (Bool.xor t.2) eq).trans (toggle _ _))
  have slide : Slide Q e N := by
    refine ⟨⟨fun x => ⟨n x,rfl⟩,fun x => ⟨n x,twice x⟩,?_⟩,?_⟩
    · intro k x y u v _ xu yv
      change n x = u at xu
      change n y = v at yv
      cases xu
      cases yv
      exact ⟨fun h t ht => (equal x y t).mp (h t ht),
        fun h t ht => (equal x y t).mpr (h t ht)⟩
    intro x u xu t et
    change n x = u at xu
    cases xu
    rcases (line (rw_align et)).resolve_left ne with to'|te
    · exact ⟨fun h => (zero x (to' ▸ sym _ _ h)).elim,
        fun h => (zero (n x) (to' ▸ sym _ _ h)).elim⟩
    cases te
    rcases x with ⟨p,q⟩
    cases p <;> cases q <;> exact Iff.rfl
  have cover : ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ Aligned Q e x := by
    intro x
    rcases cut x e with xo|eo|xe|⟨hit,_⟩
    · exact .inr (rw_align (.inr (fun ⟨k,_,xk⟩ => zero k (xo ▸ xk))))
    · exact (ne eo).elim
    · exact .inr (rw_align (.inl xe.symm))
    exact .inl ⟨e,.inl rfl,hit⟩
  let g (a : Bool) (x : RayPt) : RayPt :=
    if a then (x.1,Bool.xor x.1 x.2) else (x.2,x.1)
  have rev : ∀ a x, g a (g a x) = x := by
    rintro a ⟨p,q⟩
    cases a <;> cases p <;> cases q <;> rfl
  have law : ∀ a x y, Q x y ↔ Q (g a x) (g a y) := by
    rintro a ⟨p,q⟩ ⟨r,s⟩
    cases a <;> cases p <;> cases q <;> cases r <;> cases s <;> exact Iff.rfl
  have turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
    intro x xe
    have gx : g x.1 x = e := by
      rcases x with ⟨p,q⟩
      cases p <;> cases q
      · exact (Bool.noConfusion xe)
      · rfl
      · exact (Bool.noConfusion xe)
      rfl
    refine ⟨e,fun y z => g x.1 y = z,⟨fun y => ⟨_,rfl⟩,fun y => ⟨_,rev _ y⟩,?_⟩,
      gx,rw_align (.inl rfl)⟩
    rintro y z _ _ rfl rfl
    exact law _ y z
  have test : hs_interchange Q e := by
    apply hs_orbit_of_roots
    intro x al
    rcases (line al).resolve_left ne with xo|ex
    · exact .inl (xo.symm ▸ zero)
    exact .inr ⟨Eq,Eq,e,sc_refl Q,rfl,ex⟩
  exact ⟨Q,e,o,N,⟨sym,zero,rot,rfl,slide,rfl,cover,turn,test⟩,⟨_,live⟩,empty⟩

#print axioms hs_ray_triangle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

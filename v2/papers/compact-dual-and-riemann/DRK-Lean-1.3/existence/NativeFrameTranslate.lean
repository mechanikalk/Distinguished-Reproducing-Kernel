import Foundation
import ModelArithmetic

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

/-! ## BinaryReturnMoveScan -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Generation
variable {X : Type} {Q : X → X → Prop}
variable {f m t : X}
variable {M : X → X → Prop}
variable {R : X → X → Prop}

theorem bn_move_slide (s : Equivalent Q R) (m : Slide Q f M) :
    Slide R f M := ⟨parallel_under s m.toParallel,fun t => (s.same _ _ _).mp (m.along t)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-! ## GapCells -/
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Radial)
variable {F : Type} [Fld F]

theorem model_axis (a : F) : Radial Q pe (a, 𝟘) := by
  have eq : sm a pe = (a, 𝟘) := pair_eq (mul1 a) (mul_zero a)
  exact eq ▸ radial_sm a pe

theorem model_axis_iff (x : Pt F) : Radial Q pe x ↔ ∃ a, x=(a, 𝟘) := by
  constructor
  · intro rx
    obtain ⟨a,eq⟩ := dep pe_ne (radial_det rx)
    exact ⟨a,eq.trans (pair_eq (mul1 a) (mul_zero a))⟩
  rintro ⟨a,rfl⟩
  exact model_axis a

end Concise.FieldModel

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Generation

/-! ## DualChartInterior -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {b h k m x y z w t : X}
variable {T : X → X → Prop}

/-- Parallel motions respect identical incidence rows even when names repeat. -/
theorem dc_parallel_row (sym : ∀ x y, Q x y → Q y x) (m : Generation.Parallel Q T)
    (ab : T x y) (cd : T z w) (h : SameRow Q x z) : SameRow Q y w := by
  intro k
  have test (nk : ¬ Origin Q k) : Q y k ↔ Q w k :=
    ((m.compare nk ab cd).mp (fun t _ => h t)) k (.inl rfl)
  exact ⟨fun g => (test (fun b => b y (sym _ _ g))).mp g,
    fun g => (test (fun b => b w (sym _ _ g))).mpr g⟩

end

/-! ## RelationalRestore -/
section
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f x y : X}
open NativeIncidencePlane (Same)

/-- Equality in both pencils is only required to detect incidence.
    No hypothesis about agreement of the other table entries. -/
def rl_detect (Q : X → X → Prop) (e f : X) :=
  ∀ x y, Same Q e x y → Same Q f x y → SameRow Q x y

end

/-! ## ReturnPositiveLabMotion -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o a x : X}
variable {H J : X → X → Prop}

theorem pmv_cover (axes : ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (al : Aligned Q e x) : SameRow Q o x ∨ ∃ H J, pmv_pair Q H J ∧ H e x := by
  obtain ⟨a,r,row⟩ := al
  rcases axes _ r with eq|⟨H,J,p,ea⟩
  · subst a
    exact .inl row
  exact .inr (pmv_replace p ea row)

end

/-! ## ReturnPositiveLabInverse -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b h i j k m x y z w u v t : X}
variable {M N : X → X → Prop}
variable {H J : X → X → Prop}

/-- A paired motion fixing the reference row fixes every row of
its first component. A possible exceptional row is handled by
alignment alone, without assuming a reverse motion. -/
theorem pmv_fixed (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (outside : ¬ ∀ y, Aligned Q e y)
    (m : pmv_pair Q M N) (ee : M e e) (xz : M x z) : SameRow Q x z := by
  rcases pmv_spread sym m xz with row|sep
  · exact row
  have ex : Aligned Q e x := ⟨_,sep e e ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩
  have only (a : X) (same : ∀ y, Aligned Q y x ↔ Aligned Q y a) : SameRow Q o a := by
    apply (pmv_cover axes ((same _).mp ex)).resolve_right
    rintro ⟨_,_,p,ea⟩
    apply outside
    intro y
    obtain ⟨v,yv⟩ := m.1.1 y
    rcases pmv_spread sym m yv with fixed|off
    · have yx : Aligned Q y x := ⟨_,sep _ _ yv fixed,fun _ => Iff.rfl⟩
      exact total_aligned_flip ((p.1.2.2 ea y).mpr ((same _).mp yx))
    exact ⟨_,off _ _ ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩
  exact fun t => (only x (fun _ => Iff.rfl) t).symm.trans (only z (m.1.2.2 xz) t)

/-- Once the first component is fixed, every occupied row of
the second is fixed. An empty row lies on all directions, so both
its representatives must belong to the one exceptional row. -/
theorem pmv_other (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (outside : ¬ ∀ y, Aligned Q e y)
    (m : pmv_pair Q M N) (ee : M e e) (yv : N y v) : SameRow Q y v := by
  obtain ⟨a,r,row⟩ := m.2.1.aligned yv
  rcases r with eq|miss
  · subst a
    exact row
  have empty : Origin Q y := by
    intro x yx
    obtain ⟨u,xu⟩ := m.1.1 x
    have fixed := pmv_fixed sym axes outside m ee xu
    have same := pmv_next sym m xu fixed yv (sym _ _ yx)
    exact miss ⟨x,yx,(row x).mpr ((same x).mp yx)⟩
  have every (k : X) : Aligned Q k y :=
    ⟨y,.inr (fun ⟨t,_,yt⟩ => empty t yt),fun _ => Iff.rfl⟩
  have only (b : X) (all : ∀ k, Aligned Q k b) : SameRow Q o b := by
    apply (pmv_cover axes (all e)).resolve_right
    rintro ⟨_,_,p,eb⟩
    exact outside (fun k => total_aligned_flip ((p.1.2.2 eb k).mpr (all k)))
  exact fun t => (only y every t).symm.trans
    (only v (fun k => (m.2.1.2.2 yv k).mp (every k)) t)

/-- A preimage of the reference has a forward return from the
reference. If neither that preimage nor its predecessor is
reached directly, both have the exceptional row. Their images
then have the same row too, by the positive comparison law. -/
theorem pmv_return (axes : ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (outside : ¬ ∀ y, Aligned Q e y) (m : pmv_pair Q M N) (ae : M a e) :
    ∃ H J, pmv_pair Q H J ∧ H e a := by
  have ea := total_aligned_flip (m.1.aligned ae)
  rcases pmv_cover axes ea with oa|direct
  · obtain ⟨z,za⟩ := m.1.2.1 a
    rcases pmv_cover axes ((m.1.2.2 za e).mpr ea) with oz|⟨_,_,p,ez⟩
    · obtain ⟨b,r,row⟩ := ea
      rcases r with eq|miss
      · subst b
        exact pmv_replace (pmv_of (sc_refl Q)) (rfl : e=e) row
      have empty : Origin Q a := by
        intro t at'
        obtain ⟨w,tw⟩ := m.2.1.1 t
        have zt := (oz t).mp ((oa t).mpr at')
        exact miss ⟨w,m.2.2 ae tw at',(row w).mpr (m.2.2 za tw zt)⟩
      exact False.elim (outside fun k => total_aligned_flip ((m.1.2.2 ae k).mp
        ⟨a,.inr (fun ⟨t,_,h⟩ => empty t h),fun _ => Iff.rfl⟩))
    exact ⟨_,_,pmv_join p m,z,ez,za⟩
  exact direct

/-- Reflection is forced by forward reach along a single axis,
up to at most one exceptional label, and another direction.
No origin, row uniqueness, chart, products or step are used. -/
theorem pmv_reflect (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (outside : ¬ ∀ y, Aligned Q e y) (m : pmv_pair Q M N) : sc_pair Q M N := by
  obtain ⟨a,ae⟩ := m.1.2.1 e
  obtain ⟨H,J,p,ea⟩ := pmv_return axes outside m ae
  have both := pmv_join p m
  have ee : Chain H M e e := ⟨a,ea,ae⟩
  refine ⟨m.1,m.2.1,?_⟩
  intro x y u v xu yv
  refine ⟨m.2.2 xu yv,?_⟩
  intro uv
  obtain ⟨i,ix⟩ := p.1.2.1 x
  obtain ⟨j,jy⟩ := p.2.1.2.1 y
  have ri := pmv_fixed sym axes outside both ee (show Chain H M i u from ⟨x,ix,xu⟩)
  have rj := pmv_other sym axes outside both ee (show Chain J N j v from ⟨y,jy,yv⟩)
  exact p.2.2 ix jy (sym _ _ ((rj i).mpr (sym _ _ ((ri v).mpr uv))))

end

/-! ## ReturnEntryOne -/
section
variable {X : Type} {Q : X → X → Prop}
variable {h x y : X}

theorem ent_identity : Chain Eq Q x y ↔ Q x y :=
  ⟨fun ⟨_,eq,zy⟩ => eq.symm ▸ zy,fun h => ⟨x,rfl,h⟩⟩

end

/-! ## ReturnMotionBinary -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e a b c d h k m x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M : X → X → Prop}

/-- A live binary column, with a witness for each answer. -/
def pmr_binary (Q : X → X → Prop) (k : X) :=
  (∀ t, Radial Q k t → SameRow Q k t) ∧
  (∃ a b, Q a k ∧ ¬ Q b k) ∧ ∀ z, Q z k ∨ ¬ Q z k

theorem pmr_same (sym : ∀ x y, Q x y → Q y x) (r : pmr_binary Q k) :
    Same Q k x y ↔ (Q x k ↔ Q y k) := by
  refine ⟨fun h => h _ (.inl rfl),?_⟩
  intro h t rt
  have lift (a) : Q a k ↔ Q a t := ⟨fun u => sym _ _ ((r.1 _ rt a).mp (sym _ _ u)),
    fun u => sym _ _ ((r.1 _ rt a).mpr (sym _ _ u))⟩
  exact (lift _).symm.trans (h.trans (lift _))

theorem pmr_bridge (r : pmr_binary Q e)
    (d : Bridge Q Q D) (ke : D k e) : pmr_binary Q k := by
  obtain ⟨a,b,ae,be⟩ := r.2.1
  obtain ⟨x,xa⟩ := d.right a
  obtain ⟨y,yb⟩ := d.right b
  refine ⟨?_,⟨x,y,(d.edge xa ke).mpr ae,fun h => be ((d.edge yb ke).mp h)⟩,?_⟩
  · intro t rt
    obtain ⟨u,tu,_,ru⟩ := d.ray ke rt
    exact (ir_push_row d ke tu).mpr (r.1 u ru)
  intro z
  obtain ⟨w,zw⟩ := d.left z
  exact (r.2.2 w).imp (d.edge zw ke).mpr (fun h t => h ((d.edge zw ke).mp t))

theorem pmr_parallel (sym : ∀ x y, Q x y → Q y x) (bin : ∀ z, pmr_binary Q z)
    (m : pmx_map Q M) : Generation.Parallel Q M := by
  refine ⟨m.1,m.2.1,?_⟩
  intro k x y u v nk xu yv
  have r := bin k
  refine ⟨m.2.2 nk xu yv,?_⟩
  intro uv
  have one {a b c d} (ac : M a c) (bd : M b d)
      (cd : Same Q k c d) (ak : Q a k) : Q b k := by
    refine (r.2.2 b).resolve_right ?_
    intro bk
    have all (z) : Q z k ↔ Q d k := by
      obtain ⟨t,tz⟩ := m.2.1 z
      rcases r.2.2 t with hit|off
      · have tc := m.2.2 nk tz ac ((pmr_same sym r).mpr ⟨fun _ => ak,fun _ => hit⟩)
        exact ((pmr_same sym r).mp tc).trans ((pmr_same sym r).mp cd)
      exact (pmr_same sym r).mp (m.2.2 nk tz bd ((pmr_same sym r).mpr
        ⟨fun h => (off h).elim,fun h => (bk h).elim⟩))
    exact bk ((all b).mpr ((all a).mp ak))
  exact (pmr_same sym r).mpr ⟨one xu yv uv,one yv xu (fun z r => (uv z r).symm)⟩

theorem pmr_carry (sym : ∀ x y, Q x y → Q y x) (r : pmr_binary Q k)
    (m : Generation.Parallel Q M) (ab : M a b) (same : Q a k ↔ Q b k)
    (xy : M x y) : Q x k ↔ Q y k := by
  obtain ⟨s,_,sk,_⟩ := r.2.1
  have eq := (m.compare (fun z => z s (sym _ _ sk)) ab xy)
  have straight := (pmr_same sym r).symm.trans (eq.trans (pmr_same sym r))
  rcases r.2.2 a with t|t
  · exact ⟨fun h => (straight.mp ⟨fun _ => h,fun _ => t⟩).mp (same.mp t),
      fun h => (straight.mpr ⟨fun _ => h,fun _ => same.mp t⟩).mp t⟩
  exact ⟨fun h => (r.2.2 y).resolve_right fun no =>
    t ((straight.mpr ⟨fun u => (t (same.mpr u)).elim,fun u => (no u).elim⟩).mpr h),
    fun h => (r.2.2 x).resolve_right fun no =>
    t (same.mpr ((straight.mp ⟨fun u => (t u).elim,fun u => (no u).elim⟩).mpr h))⟩

end

/-! ## ReturnMotionFlip -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b h i j k l m x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {M : X → X → Prop}
variable {T V : X → X → Prop}

/-- If every direction is binary, the shift produces a conjugate
which fixes the first column and changes the second. -/
theorem pmr_independent (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (q : sx_quiet Q e f)
    (bin : ∀ z, pmr_binary Q z)
    (turn : ∀ z, ∃ T, Bridge Q Q T ∧ T z e)
    (joint : ∀ x y, sx_quiet Q e x → sx_quiet Q f x → sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y)
    (ez : sx_quiet Q e z) (fz : sx_quiet Q f z) :
    ¬¬ ∃ V, Generation.Parallel Q V ∧ ∀ a b, V a b →
      (Q a e ↔ Q b e) ∧ (Q a f → ¬ Q b f) := by
  intro bad
  have change {a b} (ab : M a b) (eq : SameRow Q a b) : False := by
    have rule := (pmx_contact sym step q).2 _ _ ab
    have avoid : ¬ Q a e := fun h => rule.mp h _ (.inl rfl) ((eq _).mp h)
    exact avoid (rule.mpr (fun t rt bt => avoid
      (sym _ _ (((bin e).1 _ rt a).mpr (sym _ _ ((eq t).mpr bt))))))
  have quiet {x k} (r : ¬ Q x k) : sx_quiet Q k x := fun t rt xt =>
    r (sym _ _ (((bin k).1 t rt x).mpr (sym _ _ xt)))
  obtain ⟨y,ey⟩ := step.1.1 e
  have hits : ¬¬ ∃ a, Q e a ∧ Q y a := fun no =>
    change ey ((bin e).1 y (.inr no))
  apply hits
  rintro ⟨a,ea,ya⟩
  obtain ⟨T,t,ae⟩ := turn a
  let V := ir_push T M
  have p := pmr_parallel sym bin (pmx_push t step.1)
  obtain ⟨u,eu⟩ := t.left e
  obtain ⟨v,yv⟩ := t.left y
  have uv : V u v := ⟨e,y,eu,yv,ey⟩
  have keep := fun {i j} (ij : V i j) => pmr_carry sym (bin e) p uv
    ⟨fun _ => (t.edge yv ae).mp ya,fun _ => (t.edge eu ae).mp ea⟩ ij
  apply bad
  refine ⟨V,p,fun i j ij => ⟨keep ij,?_⟩⟩
  intro it jt
  obtain ⟨w,zw⟩ := p.total z
  have kf := pmr_carry sym (bin f) p ij ⟨fun _ => jt,fun _ => it⟩ zw
  have eq := joint z w ez fz (quiet fun h => ez _ (.inl rfl) ((keep zw).mpr h))
    (quiet fun h => fz _ (.inl rfl) (kf.mpr h))
  obtain ⟨l,r,lz,rw,lr⟩ := zw
  exact change lr ((ir_push_row t lz rw).mpr eq)

theorem pmr_binary_project (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (q : sx_quiet Q e f) (bin : ∀ z, pmr_binary Q z)
    (joint : ∀ x y, sx_quiet Q e x → sx_quiet Q f x → sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y)
    (p : Generation.Parallel Q V) (keep : ∀ a b, V a b →
      (Q a e ↔ Q b e) ∧ (Q a f → ¬ Q b f))
    (xe : Q x e) (ye : Q y e) (same : Same Q f x y) : SameRow Q x y := by
  have m := pmr_parallel sym bin step.1
  obtain ⟨u,xu⟩ := m.total x
  obtain ⟨v,yv⟩ := m.total y
  have contact := (pmx_contact sym step q).2
  have eu := (contact _ _ xu).mp xe
  have ev := (contact _ _ yv).mp ye
  apply dc_parallel_row sym (parallel_reverse m) xu yv
  have off {x k} (r : ¬ Q x k) : sx_quiet Q k x := fun t rt xt =>
    r (sym _ _ (((bin k).1 t rt x).mpr (sym _ _ xt)))
  have nf := fun h : Origin Q f => (bin f).2.1.elim fun a ⟨_,af,_⟩ => h a (sym _ _ af)
  have hit := (m.compare nf xu yv).mp same f (.inl rfl)
  rcases (bin f).2.2 u with fu|fu
  · obtain ⟨a,ua⟩ := p.total u
    obtain ⟨b,vb⟩ := p.total v
    apply dc_parallel_row sym (parallel_reverse p) ua vb
    exact joint a b (off fun h => eu _ (.inl rfl) ((keep u a ua).1.mpr h))
      (off ((keep u a ua).2 fu)) (off fun h => ev _ (.inl rfl) ((keep v b vb).1.mpr h))
      (off ((keep v b vb).2 (hit.mp fu)))
  exact joint u v eu (off fu) ev (off fun h => fu (hit.mpr h))

end

/-! ## ReturnMotionThree -/
section
variable {X : Type}
variable {a b c h i j k x y z w u v t : X}
variable {M : X → X → Prop}

/-- A system with at most three readings has at most two after
merging two distinct readings. -/
theorem pmr_collapse (r : X → X → Prop) (sym : ∀ {x y}, r x y → r y x)
    (trans : ∀ {x y z}, r x y → r y z → r x z)
    (cover : ∀ i, r i a ∨ r i b ∨ r i c)
    (xy : ¬ r x y)
    (ix : ¬ r i x) (iy : ¬ r i y) (jx : ¬ r j x) (jy : ¬ r j y) : r i j := by
  have same {s t z} (p : r s z) (q : r t z) := trans p (sym q)
  have two {a b} (px : r x a) (py : r y b) (c : X)
      (u : r i a ∨ r i b ∨ r i c) (v : r j a ∨ r j b ∨ r j c) : r i j :=
    same ((u.resolve_left fun k => ix (same k px)).resolve_left fun k => iy (same k py))
      ((v.resolve_left fun k => jx (same k px)).resolve_left fun k => jy (same k py))
  have one {a b c} (px : r x a)
      (u : r i a ∨ r i b ∨ r i c) (v : r j a ∨ r j b ∨ r j c)
      (w : r y a ∨ r y b ∨ r y c) : r i j := by
    rcases w.resolve_left (fun z => xy (same px z)) with h|h
    · exact two px h c u v
    exact two px h b (u.imp_right Or.symm) (v.imp_right Or.symm)
  have rotate {a b c i} (u : r i a ∨ r i b ∨ r i c) : r i b ∨ r i c ∨ r i a :=
    u.elim (fun k => .inr (.inr k)) (fun k => k.imp_right Or.inl)
  rcases cover x with p|p|p
  · exact one p (cover i) (cover j) (cover y)
  · exact one p (rotate (cover i)) (rotate (cover j)) (rotate (cover y))
  exact one p (rotate (rotate (cover i))) (rotate (rotate (cover j))) (rotate (rotate (cover y)))

theorem pmr_three (r : X → X → Prop) (sym : ∀ {x y}, r x y → r y x)
    (trans : ∀ {x y z}, r x y → r y z → r x z)
    (cover : ∀ i, r i a ∨ r i b ∨ r i c)
    (ab : ¬ r a b) (ac : ¬ r a c) (bc : ¬ r b c)
    (onto : ∀ t, ∃ z, M z t)
    (step : ∀ {x y z w}, M x y → M z w → r x z → r y w)
    (xu : M x u) (yv : M y v) (xy : ¬ r x y) (uv : r u v) : False := by
  have few {j k} (ju : ¬ r j u) (ku : ¬ r k u) : r j k := by
    obtain ⟨p,pj⟩ := onto j
    obtain ⟨q,qk⟩ := onto k
    exact step pj qk (pmr_collapse r sym trans cover xy (fun h => ju (step pj xu h))
      (fun h => ju (trans (step pj yv h) (sym uv))) (fun h => ku (step qk xu h))
      (fun h => ku (trans (step qk yv h) (sym uv))))
  rcases cover u with ua|ub|uc
  · exact bc (few (fun h => ab (sym (trans h ua))) (fun h => ac (sym (trans h ua))))
  · exact ac (few (fun h => ab (trans h ub)) (fun h => bc (sym (trans h ub))))
  exact ab (few (fun h => ac (trans h uc)) (fun h => bc (trans h uc)))

end

/-! ## ReturnMotionTurnback -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h j k x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M : X → X → Prop}

theorem pmr_turnback (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (q : sx_quiet Q e f) (ee : Q e e)
    (axes : ∀ z, Radial Q e z → z=e ∨ z=o)
    (miss : ¬ ∃ z, Q e z ∧ Q o z) (ot : Q o t)
    (turn : ∀ k, Q e k → ∃ D a, Bridge Q Q D ∧ D k a ∧ (a=e ∨ a=o))
    (ey : M e y) : y=o := by
  have same {a b} (ao : Q a o) (bo : Q b o) : Same Q e a b := by
    intro w rw
    rcases axes w rw with rfl|rfl
    · exact ⟨fun h => (miss ⟨a,sym _ _ h,sym _ _ ao⟩).elim,
        fun h => (miss ⟨b,sym _ _ h,sym _ _ bo⟩).elim⟩
    exact ⟨fun _ => bo,fun _ => ao⟩
  have cover (z : X) : Same Q e z e ∨ Same Q e z t ∨ Same Q e z f := by
    rcases pmx_decide sym step q z with ⟨k,rk,zk⟩|quiet
    · rcases axes k rk with rfl|rfl
      · exact .inl (rb_shift_meet sym zk ee)
      exact .inr (.inl (same zk (sym _ _ ot)))
    exact .inr (.inr (fun w rw => ⟨fun h => (quiet w rw h).elim,fun h => (q w rw h).elim⟩))
  have ro : Radial Q e o := .inr miss
  have ry : Radial Q e y := by
    right
    rintro ⟨k,ek,yk⟩
    obtain ⟨D,a,d,ka,r⟩ := turn k ek
    obtain ⟨w,ow⟩ := d.left o
    obtain ⟨u,eu⟩ := d.left e
    obtain ⟨v,yv⟩ := d.left y
    have p := pmx_push d step.1
    have we : ir_push D M w u := ⟨o,e,ow,eu,step.2.1⟩
    have uv : ir_push D M u v := ⟨e,y,eu,yv,ey⟩
    have ua := (d.edge eu ka).mp ek
    have va := (d.edge yv ka).mp yk
    have diff (h : Same Q e w u) : False := by
      have wa : Q w a := (h _ (r.elim (fun eq => .inl eq.symm) fun eq => eq.symm ▸ ro)).mpr ua
      exact miss ⟨k,ek,(d.edge ow ka).mpr wa⟩
    have uv' : Same Q e u v := by
      rcases r with rfl|rfl
      · exact rb_shift_meet sym ua va
      exact same ua va
    exact pmr_three (Same Q e) (fun h z rz => (h z rz).symm)
      (fun h j z rz => (h z rz).trans (j z rz)) cover
      (fun h => miss ⟨t,sym _ _ ((h _ (.inl rfl)).mp ee),ot⟩)
      (fun h => q _ (.inl rfl) ((h _ (.inl rfl)).mp ee))
      (fun h => q _ ro ((h _ ro).mp (sym _ _ ot))) p.2.1
      (fun x => p.2.2 (fun z => z _ ee) x) we uv diff uv'
  exact (axes y ry).resolve_left fun eq =>
    (pmx_contact sym step q).2 _ _ ey |>.mp ee e (.inl rfl) (eq.symm ▸ ee)

end

/-! ## ReturnExcOrbit -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e a b d h m x y z u v t : X}
variable {D : X → X → Prop}

/-- Moving both entries into a common frame transports radial coverage
    to every aligned pair. No isolated point is needed. -/
theorem ex_orbit (_sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (al : Aligned Q x y) : ∃ P R, sc_pair Q P R ∧ P x y := by
  obtain ⟨a,_,d,xa,ea⟩ := turn x
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨_,_,m,u⟩ := ex_cover_axis axes ea
  have ab := four_aligned d xa yb al
  have eb := total_aligned_flip ((m.1.2.2 u b).mpr (total_aligned_flip ab))
  obtain ⟨_,_,n,v⟩ := ex_cover_axis axes eb
  exact ⟨_,_,ir_pair d.flip (sc_join (rb_shift_back m) n),a,b,xa,yb,e,u,v⟩

theorem ex_reverse (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (h : sx_quiet Q x y) : sx_quiet Q y x := by
  intro t rt xt
  obtain ⟨_,_,m,yt⟩ := ex_orbit sym axes turn
    (show Aligned Q y t from ⟨t,rt,fun _ => Iff.rfl⟩)
  obtain ⟨b,bx⟩ := m.2.1.2.1 x
  obtain ⟨a,ra,row⟩ := total_aligned_flip (m.2.1.aligned bx)
  exact h a ra (sym _ _ ((row y).mpr (((sc_swap sym m).2.2 bx yt).mpr xt)))

theorem ex_live (ne : ¬ Origin Q e)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) (x : X) :
    ¬ Origin Q x := by
  obtain ⟨_,_,d,xa,ea⟩ := turn x
  obtain ⟨_,_,m,u⟩ := ex_cover_axis axes ea
  exact fun z => ne ((sc_origin m u).mpr ((d.origin xa).mp z))

theorem ex_self (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (self : sx_quiet Q e e) (x : X) : sx_quiet Q x x := by
  obtain ⟨a,_,d,xa,ea⟩ := turn x
  obtain ⟨_,_,m,u⟩ := ex_cover_axis axes ea
  have off : sx_quiet Q e a := by
    intro t rt at'
    obtain ⟨b,rb,eb⟩ := (rb_contact_move (e:=e) sym m u).mpr ⟨t,rt,at'⟩
    exact self b rb eb
  have same : sx_quiet Q a a := by
    intro t rt at'
    have al : Aligned Q a t := ⟨t,rt,fun _ => Iff.rfl⟩
    obtain ⟨b,rb,row⟩ := total_aligned_flip ((m.1.2.2 u t).mpr (total_aligned_flip al))
    exact off b rb (sym _ _ ((row a).mpr (sym _ _ at')))
  exact rr_quiet d.flip xa xa same

end

/-! ## ReturnExposureBase -/
section
variable {X : Type} {Q : X → X → Prop}
variable {a b c h i j k l m x y u v t : X}
variable {s g : X}

theorem ev_trans (a : ev_link Q x y u v) (b : ev_link Q u v s t) :
    ev_link Q x y s t := fun A h g => b A h (a A h g)

theorem ev_back (s : ev_step Q x y u) : ev_step Q u y x :=
  fun k q t rt => (s k q t rt).symm

theorem ev_reverse (r : ev_link Q x y u v) : ev_link Q u v x y := by
  intro A h a
  exact r (fun b c => A b c → A x y)
    ⟨fun l i j s g m => g (h.1 j i l (ev_back s) m),
     fun l i j s g m => g (h.2.1 l j i (ev_back s) m),
     fun i j g m => g (h.2.2 j i m)⟩ (fun m => m) a

theorem ev_flat (Q : X → X → Prop) (x y : X) : ev_link Q x x y y :=
  fun _ h => h.2.2 x y

end

/-! ## ReturnGeoCross -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e m y z : X}
variable {M N : X → X → Prop}

theorem ge_same_direction (m : sc_pair Q M N) {P R : X → X → Prop}
    (p : sc_pair Q P R) (ey : M e y) (ez : P e z) : Aligned Q y z :=
  (p.1.2.2 ez y).mp (total_aligned_flip (m.1.aligned ey))

end

/-! ## ReturnGeoFaithful -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c m x y z u v : X}
variable {M N : X → X → Prop}

/-- A first component fixing the reference fixes every row. The
    second component, shifts and turns need no fixed-point tests. -/
theorem ge_fixed_base (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a)
    (pin : ∀ x, Aligned Q e x → Radial Q e x) (outside : ¬ ∀ y, Aligned Q e y)
    (m : sc_pair Q M N)
    (eu : M e u) (er : SameRow Q e u) (xz : M x z) : SameRow Q x z := by
  rcases ge_spread sym m xz with row|sep
  · exact row
  have rx := sep e u eu er
  have no : ¬ ∃ P R, sc_pair Q P R ∧ P e x := by
    rintro ⟨P,R,p,ex⟩
    apply outside
    intro y
    obtain ⟨v,yv⟩ := m.1.1 y
    rcases ge_spread sym m yv with same|off
    · have yx : Aligned Q y x := ⟨_,sep _ _ yv same,fun _ => Iff.rfl⟩
      exact total_aligned_flip ((p.1.2.2 ex y).mpr yx)
    exact ⟨_,off _ _ eu er,fun _ => Iff.rfl⟩
  have xo := (axes _ rx).resolve_right no
  have rz := pin _ ((m.1.2.2 xz e).mp ⟨x,rx,fun _ => Iff.rfl⟩)
  have zo := (axes _ rz).resolve_right (by
    rintro ⟨_,_,p,ez⟩
    exact no ⟨_,_,sc_join p (rb_shift_back m),z,ez,xz⟩)
  have eq := xo.trans zo.symm
  cases eq
  exact fun _ => Iff.rfl

/-- Agreement at one row determines the whole paired action. -/
theorem ge_determined {P R : X → X → Prop}
    (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a)
    (pin : ∀ x, Aligned Q e x → Radial Q e x) (outside : ¬ ∀ y, Aligned Q e y)
    (m : sc_pair Q M N) (p : sc_pair Q P R)
    (ea : M e a) (eb : P e b) (eq : SameRow Q a b)
    (xy : M x y) (xz : P x z) : SameRow Q y z := by
  obtain ⟨u,ub⟩ := m.1.2.1 b
  obtain ⟨v,vz⟩ := m.1.2.1 z
  have r := ge_fixed_base sym axes pin outside (sc_join p (rb_shift_back m))
    ⟨b,eb,ub⟩ ((ge_rows m ea ub).mpr eq) (show Chain P (fun a c => M c a) x v from ⟨z,xz,vz⟩)
  exact (ge_rows m xy vz).mp r

end

/-! ## ReturnMeetOdd -/
section
variable {X : Type} {Q : X → X → Prop}
variable {f a b c d h i j x y z w u v t : X}
variable {C U V : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

/-- A symmetric pairing that moves every row cannot act on exactly
nine distinct rows. Remove any two partners from a closed collection,
keeping the remaining rows closed under the pairing. -/
theorem mt_odd {a b c d f g h i j : X}
    (pair : X → X → Prop)
    (total : ∀ x, ∃ y, pair x y)
    (symm : ∀ x y, pair x y → pair y x)
    (_single : ∀ x y z, pair x y → pair x z → SameRow Q y z)
    (move : ∀ x w y z, SameRow Q x w → pair x y → pair w z → SameRow Q y z)
    (apart : ∀ x y, pair x y → ¬ SameRow Q x y)
    (cover : ∀ x, SameRow Q x a ∨ SameRow Q x b ∨ SameRow Q x c ∨ SameRow Q x d ∨ SameRow Q x f ∨
      SameRow Q x g ∨ SameRow Q x h ∨ SameRow Q x i ∨ SameRow Q x j)
    (distinct :
      ¬ SameRow Q a b ∧ ¬ SameRow Q a c ∧ ¬ SameRow Q a d ∧ ¬ SameRow Q a f ∧ ¬ SameRow Q a g ∧ ¬ SameRow Q a h ∧ ¬ SameRow Q a i ∧ ¬ SameRow Q a j ∧
      ¬ SameRow Q b c ∧ ¬ SameRow Q b d ∧ ¬ SameRow Q b f ∧ ¬ SameRow Q b g ∧ ¬ SameRow Q b h ∧ ¬ SameRow Q b i ∧ ¬ SameRow Q b j ∧
      ¬ SameRow Q c d ∧ ¬ SameRow Q c f ∧ ¬ SameRow Q c g ∧ ¬ SameRow Q c h ∧ ¬ SameRow Q c i ∧ ¬ SameRow Q c j ∧
      ¬ SameRow Q d f ∧ ¬ SameRow Q d g ∧ ¬ SameRow Q d h ∧ ¬ SameRow Q d i ∧ ¬ SameRow Q d j ∧
      ¬ SameRow Q f g ∧ ¬ SameRow Q f h ∧ ¬ SameRow Q f i ∧ ¬ SameRow Q f j ∧
      ¬ SameRow Q g h ∧ ¬ SameRow Q g i ∧ ¬ SameRow Q g j ∧
      ¬ SameRow Q h i ∧ ¬ SameRow Q h j ∧
      ¬ SameRow Q i j) : False := by
  let R := SameRow Q
  have refl (x : X) : R x x := fun _ => Iff.rfl
  have rev {x y : X} (r : R x y) : R y x := fun z => (r z).symm
  have chain {x y z : X} (p : R x y) (q : R y z) : R x z :=
    fun t => (p t).trans (q t)
  let cut (V : X → Prop) (x : X) (W : X → Prop) :=
    ¬ W x ∧ ∀ t, V t ↔ R t x ∨ W t
  let add (C : (X → Prop) → Prop) (V : X → Prop) :=
    ∃ x W, C W ∧ cut V x W
  let empty (V : X → Prop) := ∀ t, ¬ V t
  let stable (C : (X → Prop) → Prop) :=
    ∀ V, C V → ∀ x y, R x y → V x → V y
  let regular (C : (X → Prop) → Prop) :=
    stable C ∧ ∀ V, add C V → ∀ x, V x → ∃ W, C W ∧ cut V x W
  have relabel {V W : X → Prop} {x a : X} (eq : R x a)
      (keep : ∀ r s, R r s → W r → W s) (split : cut V a W) : cut V x W := by
    refine ⟨fun wx => split.1 (keep x a eq wx),fun t => (split.2 t).trans ?_⟩
    exact or_congr ⟨fun h => chain h (rev eq), fun h => chain h eq⟩ Iff.rfl
  have base : regular empty := by
    have keep : stable empty := fun _ c x _ _ h => (c x h).elim
    refine ⟨keep,?_⟩
    rintro V ⟨a,W,c,split⟩ x vx
    exact ⟨W,c,relabel (((split.2 x).mp vx).resolve_right (c x)) (keep W c) split⟩
  have advance {C : (X → Prop) → Prop} (good : regular C) : regular (add C) := by
    have keep : stable (add C) := by
      rintro V ⟨a,W,c,_,u⟩ x y xy vx
      exact (u y).mpr (((u x).mp vx).imp (fun xa => chain (rev xy) xa) (good.1 W c x y xy))
    refine ⟨keep,?_⟩
    rintro V ⟨a,W,c,split⟩ x vx
    rcases (split.2 x).mp vx with xa|wx
    · exact ⟨W,c,relabel xa (keep W c) split⟩
    obtain ⟨U,d,nx,u⟩ := good.2 W c x wx
    refine ⟨fun y => R y a ∨ U y,⟨a,U,d,fun h => split.1 ((u a).mpr (.inr h)),fun _ => Iff.rfl⟩,
      fun h => h.elim (fun xa => split.1 (keep W c x a xa wx)) nx,?_⟩
    intro t
    apply ((split.2 t).trans (or_congr Iff.rfl (u t))).trans
    exact ⟨fun h => h.elim (fun ta => .inr (.inl ta)) (fun r => r.imp id Or.inr),
      fun h => h.elim (fun tx => .inr (.inl tx)) (fun r => r.imp id Or.inr)⟩

  let closed (V : X → Prop) := ∀ x y, V x → pair x y → V y
  let impossible (C : (X → Prop) → Prop) := ∀ V, add C V → closed V → False
  have one : impossible empty := by
    rintro V ⟨x,W,c,_,u⟩ doneV
    obtain ⟨y,xy⟩ := total x
    have vy := doneV x y ((u x).mpr (.inl (refl x))) xy
    exact apart x y xy (rev (((u y).mp vy).resolve_right (c y)))
  have twoMore {C : (X → Prop) → Prop} (good : regular C)
      (no : impossible C) : impossible (add (add C)) := by
    rintro V ⟨x,W,c,nx,v⟩ doneV
    obtain ⟨y,xy⟩ := total x
    have vy := doneV x y ((v x).mpr (.inl (refl x))) xy
    have wy := ((v y).mp vy).resolve_left fun yx => apart x y xy (rev yx)
    obtain ⟨U,d,ny,w⟩ := (advance good).2 W c y wy
    apply no U d
    intro z t uz zt
    have wz := (w z).mpr (.inr uz)
    have vt := doneV z t ((v z).mpr (.inr wz)) zt
    have wt := ((v t).mp vt).resolve_left fun tx =>
      ny ((advance good).1 U d z y (move t x z y tx (symm z t zt) xy) uz)
    exact ((w t).mp wt).resolve_left fun ty =>
      nx ((advance (advance good)).1 W c z x (move t y z x ty (symm z t zt) (symm x y xy)) wz)
  have r2 := advance (advance base)
  have r4 := advance (advance r2)
  have r6 := advance (advance r4)
  have nine := twoMore r6 (twoMore r4 (twoMore r2 (twoMore base one)))
  have cons {C : (X → Prop) → Prop} {V : X → Prop} (x : X) (no : ¬ V x) (c : C V) :
      add C (fun t => R t x ∨ V t) :=
    ⟨x,V,c,no,fun _ => Iff.rfl⟩
  obtain ⟨nab,nac,nad,naf,nag,nah,nai,naj,
    nbc,nbd,nbf,nbg,nbh,nbi,nbj,
    ncd,ncf,ncg,nch,nci,ncj,
    ndf,ndg,ndh,ndi,ndj,
    nfg,nfh,nfi,nfj,
    ngh,ngi,ngj,
    nhi,nhj,
    nij⟩ := distinct
  refine nine (fun x => R x a ∨ R x b ∨ R x c ∨ R x d ∨ R x f ∨ R x g ∨ R x h ∨ R x i ∨ R x j) ?_ (fun _ y _ _ => cover y)
  refine cons a (fun h => h.elim nab (fun h => h.elim nac (fun h => h.elim nad (fun h => h.elim naf (fun h => h.elim nag (fun h => h.elim nah (fun h => h.elim nai naj))))))) ?_
  refine cons b (fun h => h.elim nbc (fun h => h.elim nbd (fun h => h.elim nbf (fun h => h.elim nbg (fun h => h.elim nbh (fun h => h.elim nbi nbj)))))) ?_
  refine cons c (fun h => h.elim ncd (fun h => h.elim ncf (fun h => h.elim ncg (fun h => h.elim nch (fun h => h.elim nci ncj))))) ?_
  refine cons d (fun h => h.elim ndf (fun h => h.elim ndg (fun h => h.elim ndh (fun h => h.elim ndi ndj)))) ?_
  refine cons f (fun h => h.elim nfg (fun h => h.elim nfh (fun h => h.elim nfi nfj))) ?_
  refine cons g (fun h => h.elim ngh (fun h => h.elim ngi ngj)) ?_
  refine cons h (fun h => h.elim nhi nhj) ?_
  refine cons i nij ?_
  exact ⟨j,fun _ => False,fun _ h => h,id,fun t =>
    ⟨fun h => .inl h,fun h => h.elim id False.elim⟩⟩

end

/-! ## ReturnMeetStillDir -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {a b x y t : X}
open NativeIncidencePlane (Same)
variable {M : X → X → Prop}

/-- A direction is labelled by the point with a loop and the point
with no loop. Some labels may have identical incidence rows. -/
def mt_st_dir (Q : X → X → Prop) (a b : X) :=
  Q a a ∧ ¬ Q b a ∧ ¬ Q b b ∧ (∃ t, Q b t) ∧ (¬ ∃ t, Q a t ∧ Q b t) ∧
  (∀ t, Radial Q a t → SameRow Q t a ∨ SameRow Q t b) ∧
  (∀ x, Q x a ∨ Q x b ∨ sx_quiet Q a x)

/-- On every direction the parallel motion acts by the identity or
one of the two cyclic permutations of the three possible answers. -/
def mt_st_rot (Q M : X → X → Prop) :=
  Generation.Parallel Q M ∧ ∀ a b, mt_st_dir Q a b →
    (∀ x y, M x y → Same Q a x y) ∨
    (∀ x y, M x y → (Q x a ↔ Q y b) ∧ (Q x b ↔ sx_quiet Q a y) ∧
      (sx_quiet Q a x ↔ Q y a)) ∨
    (∀ x y, M x y → (Q x a ↔ sx_quiet Q a y) ∧ (Q x b ↔ Q y a) ∧
      (sx_quiet Q a x ↔ Q y b))

end

/-! ## ReturnMeetColours -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {a b d h x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {M : X → X → Prop}

/-- The two positive readings and their joint absence exhaust the
answers on this direction, including all aliases of its two labels. -/
theorem mt_colours (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b) :
    Same Q a x y ↔ (Q x a ↔ Q y a) ∧ (Q x b ↔ Q y b) ∧
      (sx_quiet Q a x ↔ sx_quiet Q a y) := by
  have ab : Radial Q a b := .inr d.2.2.2.2.1
  constructor
  · intro s
    exact ⟨s a (.inl rfl),s b ab,fun h t rt yt => h _ rt ((s _ rt).mpr yt),
      fun h t rt xt => h _ rt ((s _ rt).mp xt)⟩
  intro h t rt
  have useRow {p q u : X} (r : SameRow Q p q) : Q u p ↔ Q u q :=
    ⟨fun up => sym _ _ ((r u).mp (sym _ _ up)),fun uq => sym _ _ ((r u).mpr (sym _ _ uq))⟩
  rcases d.2.2.2.2.2.1 t rt with r|r
  · exact (useRow r).trans (h.1.trans (useRow r).symm)
  exact (useRow r).trans (h.2.1.trans (useRow r).symm)

theorem mt_equal (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b) :
    (Q x a ∧ Q y a) ∨ (Q x b ∧ Q y b) ∨
      (sx_quiet Q a x ∧ sx_quiet Q a y) → Same Q a x y := by
  rintro (⟨xa,ya⟩|⟨xb,yb⟩|⟨qx,qy⟩)
  · exact rb_shift_meet sym xa ya
  · have stop {z} (zb : Q z b) (za : Q z a) :=
      d.2.2.2.2.1 ⟨z,sym _ _ za,sym _ _ zb⟩
    have no {z} (zb : Q z b) (q : sx_quiet Q a z) := q b (.inr d.2.2.2.2.1) zb
    exact (mt_colours sym d).mpr ⟨⟨fun h => (stop xb h).elim,fun h => (stop yb h).elim⟩,
      ⟨fun _ => yb,fun _ => xb⟩,fun h => (no xb h).elim,fun h => (no yb h).elim⟩
  exact fun t rt => ⟨fun h => (qx t rt h).elim,fun h => (qy t rt h).elim⟩

theorem mt_shift_neq (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (h : (Q x a ↔ Q y b) ∧ (Q x b ↔ sx_quiet Q a y) ∧ (sx_quiet Q a x ↔ Q y a)) :
    ¬ Same Q a x y := by
  intro eq
  obtain ⟨u,v,w⟩ := (mt_colours sym d).mp eq
  rcases d.2.2.2.2.2.2 x with xa|xb|qx
  · exact d.2.2.2.2.1 ⟨y,sym _ _ (u.mp xa),sym _ _ (h.1.mp xa)⟩
  · exact h.2.1.mp xb b (.inr d.2.2.2.2.1) (v.mp xb)
  exact w.mp qx a (.inl rfl) (h.2.2.mp qx)

theorem mt_split (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b) (r : mt_st_rot Q M) :
    (∀ x y, M x y → Same Q a x y) ∨ (∀ x y, M x y → ¬ Same Q a x y) := by
  rcases r.2 a b d with h|h|h
  · exact .inl h
  · exact .inr fun _ _ xy => mt_shift_neq sym d (h _ _ xy)
  right
  intro x y xy eq
  obtain ⟨u,v,w⟩ := h _ _ xy
  exact mt_shift_neq sym d (x:=y) (y:=x) ⟨v.symm,w.symm,u.symm⟩ (fun t rt => (eq t rt).symm)

end

/-! ## ReturnMeetCompose -/
section
variable {X : Type} {Q : X → X → Prop}
variable {a b d h i j k x y z u v t : X}
open NativeIncidencePlane (Same)
variable {M N : X → X → Prop}

/-- Composition preserves the three cyclic orders on every direction. -/
theorem mt_join (sym : ∀ x y, Q x y → Q y x)
    (r : mt_st_rot Q M) (s : mt_st_rot Q N) : mt_st_rot Q (Chain M N) := by
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro x
      obtain ⟨y,xy⟩ := r.1.total x
      obtain ⟨z,yz⟩ := s.1.total y
      exact ⟨z,y,xy,yz⟩
    · intro z
      obtain ⟨y,yz⟩ := s.1.onto z
      obtain ⟨x,xy⟩ := r.1.onto y
      exact ⟨x,y,xy,yz⟩
    rintro k x y u v nk ⟨i,xi,iy⟩ ⟨j,uj,jv⟩
    exact (r.1.compare nk xi uj).trans (s.1.compare nk iy jv)
  intro a b d
  rcases r.2 _ _ d with g|g|g <;> rcases s.2 _ _ d with h|h|h
  · left
    rintro x z ⟨y,xy,yz⟩
    have p := (mt_colours sym d).mp (g x y xy)
    have q := (mt_colours sym d).mp (h y z yz)
    exact (mt_colours sym d).mpr ⟨p.1.trans q.1, p.2.1.trans q.2.1, p.2.2.trans q.2.2⟩
  · right; left
    rintro x z ⟨y,xy,yz⟩
    have p := (mt_colours sym d).mp (g x y xy)
    have q := h y z yz
    exact ⟨p.1.trans q.1, p.2.1.trans q.2.1, p.2.2.trans q.2.2⟩
  · right; right
    rintro x z ⟨y,xy,yz⟩
    have p := (mt_colours sym d).mp (g x y xy)
    have q := h y z yz
    exact ⟨p.1.trans q.1, p.2.1.trans q.2.1, p.2.2.trans q.2.2⟩
  · right; left
    rintro x z ⟨y,xy,yz⟩
    have p := g x y xy
    have q := (mt_colours sym d).mp (h y z yz)
    exact ⟨p.1.trans q.2.1, p.2.1.trans q.2.2, p.2.2.trans q.1⟩
  · right; right
    rintro x z ⟨y,xy,yz⟩
    have p := g x y xy
    have q := h y z yz
    exact ⟨p.1.trans q.2.1, p.2.1.trans q.2.2, p.2.2.trans q.1⟩
  · left
    rintro x z ⟨y,xy,yz⟩
    have p := g x y xy
    have q := h y z yz
    exact (mt_colours sym d).mpr ⟨p.1.trans q.2.1, p.2.1.trans q.2.2, p.2.2.trans q.1⟩
  · right; right
    rintro x z ⟨y,xy,yz⟩
    have p := g x y xy
    have q := (mt_colours sym d).mp (h y z yz)
    exact ⟨p.1.trans q.2.2, p.2.1.trans q.1, p.2.2.trans q.2.1⟩
  · left
    rintro x z ⟨y,xy,yz⟩
    have p := g x y xy
    have q := h y z yz
    exact (mt_colours sym d).mpr ⟨p.1.trans q.2.2, p.2.1.trans q.1, p.2.2.trans q.2.1⟩
  · right; left
    rintro x z ⟨y,xy,yz⟩
    have p := g x y xy
    have q := h y z yz
    exact ⟨p.1.trans q.2.2, p.2.1.trans q.1, p.2.2.trans q.2.1⟩

/-- The consecutive three readings of a moving direction are distinct. -/
theorem mt_distinct (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b) (r : mt_st_rot Q M)
    (move : ∀ x y, M x y → ¬ Same Q a x y) (xy : M x y) (yz : M y z) :
    ¬ Same Q a x y ∧ ¬ Same Q a x z ∧ ¬ Same Q a y z := by
  refine ⟨move _ _ xy,?_,move _ _ yz⟩
  rcases r.2 _ _ d with h|h|h
  · exact (move _ _ xy (h _ _ xy)).elim
  · have p := h _ _ xy
    have q := h _ _ yz
    intro eq
    exact mt_shift_neq sym d (x:=z) (y:=x)
      ⟨(p.2.1.trans q.2.2).symm,(p.2.2.trans q.1).symm,(p.1.trans q.2.1).symm⟩
      (fun t rt => (eq _ rt).symm)
  have p := h _ _ xy
  have q := h _ _ yz
  exact mt_shift_neq sym d ⟨p.1.trans q.2.2,p.2.1.trans q.1,p.2.2.trans q.2.1⟩

theorem mt_visit (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b) (r : mt_st_rot Q M)
    (move : ∀ x y, M x y → ¬ Same Q a x y) (xy : M x y) (yz : M y z) (t : X) :
    Same Q a x t ∨ Same Q a y t ∨ Same Q a z t := by
  rcases r.2 _ _ d with h|h|h
  · exact (move _ _ xy (h _ _ xy)).elim
  · have p := h _ _ xy
    have q := h _ _ yz
    rcases d.2.2.2.2.2.2 x with hx|hx|hx <;> rcases d.2.2.2.2.2.2 t with ht|ht|ht
    · exact .inl (mt_equal sym d (.inl (⟨hx,ht⟩)))
    · exact .inr (.inl (mt_equal sym d (.inr (.inl (⟨p.1.mp hx,ht⟩)))))
    · exact .inr (.inr (mt_equal sym d (.inr (.inr (⟨q.2.1.mp (p.1.mp hx),ht⟩)))))
    · exact .inr (.inr (mt_equal sym d (.inl (⟨q.2.2.mp (p.2.1.mp hx),ht⟩))))
    · exact .inl (mt_equal sym d (.inr (.inl (⟨hx,ht⟩))))
    · exact .inr (.inl (mt_equal sym d (.inr (.inr (⟨p.2.1.mp hx,ht⟩)))))
    · exact .inr (.inl (mt_equal sym d (.inl (⟨p.2.2.mp hx,ht⟩))))
    · exact .inr (.inr (mt_equal sym d (.inr (.inl (⟨q.1.mp (p.2.2.mp hx),ht⟩)))))
    · exact .inl (mt_equal sym d (.inr (.inr (⟨hx,ht⟩))))
  · have p := h _ _ xy
    have q := h _ _ yz
    rcases d.2.2.2.2.2.2 x with hx|hx|hx <;> rcases d.2.2.2.2.2.2 t with ht|ht|ht
    · exact .inl (mt_equal sym d (.inl (⟨hx,ht⟩)))
    · exact .inr (.inr (mt_equal sym d (.inr (.inl (⟨q.2.2.mp (p.1.mp hx),ht⟩)))))
    · exact .inr (.inl (mt_equal sym d (.inr (.inr (⟨p.1.mp hx,ht⟩)))))
    · exact .inr (.inl (mt_equal sym d (.inl (⟨p.2.1.mp hx,ht⟩))))
    · exact .inl (mt_equal sym d (.inr (.inl (⟨hx,ht⟩))))
    · exact .inr (.inr (mt_equal sym d (.inr (.inr (⟨q.1.mp (p.2.1.mp hx),ht⟩)))))
    · exact .inr (.inr (mt_equal sym d (.inl (⟨q.2.1.mp (p.2.2.mp hx),ht⟩))))
    · exact .inr (.inl (mt_equal sym d (.inr (.inl (⟨p.2.2.mp hx,ht⟩)))))
    · exact .inl (mt_equal sym d (.inr (.inr (⟨hx,ht⟩))))

end

/-! ## ReturnMeetIndependent -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h l m x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {M N : X → X → Prop}
variable {T : X → X → Prop}
variable {g : X}

/-- A motion acting by a cycle everywhere would take the reference to
two distinct rows on its own direction, both different from the reference. -/
theorem mt_some_fixed (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b))
    (de : mt_st_dir Q e o) (r : mt_st_rot Q M)
    (bad : ∀ a b, mt_st_dir Q a b → (∀ x y, M x y → Same Q a x y) → False) :
    False := by
  obtain ⟨x,ex⟩ := r.1.total e
  obtain ⟨y,xy⟩ := r.1.total x
  have all (a b : X) (d : mt_st_dir Q a b) :=
    mt_distinct sym d r ((mt_split sym d r).resolve_left (bad a b d)) ex xy
  have miss (t : X) (et : Q e t) : ¬ Q x t ∧ ¬ Q y t := by
    obtain ⟨a,b,d,rfl|rfl⟩ := cover t
    · exact ⟨fun h => (all _ _ d).1 (mt_equal sym d (.inl ⟨et,h⟩)),
        fun h => (all _ _ d).2.1 (mt_equal sym d (.inl ⟨et,h⟩))⟩
    exact ⟨fun h => (all _ _ d).1 (mt_equal sym d (.inr (.inl ⟨et,h⟩))),
      fun h => (all _ _ d).2.1 (mt_equal sym d (.inr (.inl ⟨et,h⟩)))⟩
  have rx : Radial Q e x := .inr fun ⟨t,et,xt⟩ => (miss t et).1 xt
  have ry : Radial Q e y := .inr fun ⟨t,et,yt⟩ => (miss t et).2 yt
  obtain ⟨u,v,w⟩ := all e o de
  have xo := (de.2.2.2.2.2.1 x rx).resolve_left fun p => u fun t _ => (p t).symm
  have yo := (de.2.2.2.2.2.1 y ry).resolve_left fun p => v fun t _ => (p t).symm
  exact w (fun t _ => (xo t).trans (yo t).symm)

/-- Correct the new displacement by zero, one or two applications
of the first cycle. The correction fixes the chosen reading at e
and leaves the change on a second direction intact. -/
theorem mt_correct (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (r : mt_st_rot Q M) (m : ∀ x y, M x y → ¬ Same Q a x y)
    (frozen : ∀ x y, M x y → Same Q c x y)
    (s : mt_st_rot Q N) (n : ∀ x y, N x y → ¬ Same Q c x y) (e : X) :
    ∃ T z, mt_st_rot Q T ∧ T e z ∧ Same Q a e z ∧ ¬ Same Q c e z := by
  obtain ⟨x,ex⟩ := s.1.total e
  obtain ⟨y,xy⟩ := r.1.total x
  obtain ⟨z,yz⟩ := r.1.total y
  rcases mt_visit sym d r m xy yz e with xe|ye|ze
  · exact ⟨N,x,s,ex,fun t rt => (xe _ rt).symm,n _ _ ex⟩
  · refine ⟨_,y,mt_join sym s r,⟨x,ex,xy⟩,fun t rt => (ye _ rt).symm,?_⟩
    intro eq
    exact n _ _ ex fun t rt => (eq _ rt).trans (frozen _ _ xy t rt).symm
  refine ⟨_,z,mt_join sym (mt_join sym s r) r,⟨y,⟨x,ex,xy⟩,yz⟩,fun t rt => (ze _ rt).symm,?_⟩
  intro eq
  exact n _ _ ex fun t rt =>
    ((eq _ rt).trans (frozen _ _ yz t rt).symm).trans (frozen _ _ xy t rt).symm

/-- If two readings isolate the reference then one direction may
be cycled with the other held fixed. Only elimination into False is
needed, so the proof never assumes a way to search all directions. -/
theorem mt_free (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b))
    (rotate : ∀ a b, mt_st_dir Q a b → ∃ T, mt_st_rot Q T ∧ ∀ x y, T x y → ¬ Same Q a x y)
    (de : mt_st_dir Q e o) (ab : mt_st_dir Q a b) (fg : mt_st_dir Q f g)
    (isolate : ∀ x, Same Q a e x → Same Q f e x → x=e)
    (stop : ∀ T, mt_st_rot Q T → (∀ x y, T x y → Same Q a x y) →
      (∀ x y, T x y → ¬ Same Q f x y) → False) : False := by
  obtain ⟨M,r,m⟩ := rotate _ _ ab
  apply mt_some_fixed sym cover de r
  intro c d cd fixed
  obtain ⟨N,s,n⟩ := rotate _ _ cd
  obtain ⟨T,z,h,ez,read,diff⟩ := mt_correct sym ab r m fixed s n e
  apply stop T h
  · exact (mt_split sym ab h).resolve_right fun l => l _ _ ez read
  apply (mt_split sym fg h).resolve_left
  intro q
  have eq := isolate z read (q _ _ ez)
  subst z
  exact diff (fun _ _ => Iff.rfl)

end

/-! ## ReturnMeetMate -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {a b c d h i j x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {T : X → X → Prop}

/-- A moving ternary reading reaches the non-loop column in at most
two steps, regardless of the chosen orientation. -/
theorem mt_mate_reach (d : mt_st_dir Q a b) (r : mt_st_rot Q T)
    (move : ∀ x y, T x y → ¬ Same Q a x y) (xu : T x u) (uv : T u v) :
    Q x b ∨ Q u b ∨ Q v b := by
  rcases r.2 a b d with stop|pos|neg
  · exact (move x u xu (stop x u xu)).elim
  · rcases d.2.2.2.2.2.2 x with xa|xb|q
    · exact .inr (.inl ((pos _ _ xu).1.mp xa))
    · exact .inl xb
    exact .inr (.inr ((pos _ _ uv).1.mp ((pos _ _ xu).2.2.mp q)))
  rcases d.2.2.2.2.2.2 x with xa|xb|q
  · exact .inr (.inr ((neg _ _ uv).2.2.mp ((neg _ _ xu).1.mp xa)))
  · exact .inl xb
  exact .inr (.inl ((neg _ _ xu).2.2.mp q))

/-- Once both entries hit the non-loop column, the full comparison
there agrees. Parallelism carries this agreement back to the start. -/
theorem mt_mate_same (sym : ∀ x y, Q x y → Q y x)
    (rotate : ∀ a b, mt_st_dir Q a b → ∃ T, mt_st_rot Q T ∧ ∀ x y, T x y → ¬ Same Q a x y)
    (d : mt_st_dir Q a b) (s : Same Q a x y) : Same Q b x y := by
  obtain ⟨T,r,move⟩ := rotate a b d
  obtain ⟨t,bt⟩ := d.2.2.2.1
  have na : ¬ Origin Q a := fun h => h a d.1
  have nb : ¬ Origin Q b := fun h => h t bt
  have rb : Radial Q a b := .inr d.2.2.2.2.1
  obtain ⟨u,xu⟩ := r.1.total x
  obtain ⟨v,uv⟩ := r.1.total u
  obtain ⟨i,yi⟩ := r.1.total y
  obtain ⟨j,ij⟩ := r.1.total i
  have su := (r.1.compare na xu yi).mp s
  have sv := (r.1.compare na uv ij).mp su
  rcases mt_mate_reach d r move xu uv with xb|ub|vb
  · exact rb_shift_meet sym xb ((s b rb).mp xb)
  · exact (r.1.compare nb xu yi).mpr (rb_shift_meet sym ub ((su b rb).mp ub))
  exact (r.1.compare nb xu yi).mpr
    ((r.1.compare nb uv ij).mpr (rb_shift_meet sym vb ((sv b rb).mp vb)))

theorem mt_mate_loop (sym : ∀ x y, Q x y → Q y x)
    (same : SameRow Q x w) (xx : Q x x) : Q w w :=
  (same w).mp (sym _ _ ((same x).mp xx))

/-- Two loops paired to the same non-loop row cannot be distinguished
by any column. First rule out a quiet reading between the loops. -/
theorem mt_mate_transfer (sym : ∀ x y, Q x y → Q y x)
    (rotate : ∀ a b, mt_st_dir Q a b → ∃ T, mt_st_rot Q T ∧ ∀ x y, T x y → ¬ Same Q a x y)
    (d : mt_st_dir Q a b) (p : mt_st_dir Q c w)
    (row : SameRow Q b w) (t : X) (at' : Q a t) : Q c t := by
  have off : Radial Q b c := .inr (by
    rintro ⟨j,bj,cj⟩
    exact p.2.2.2.2.1 ⟨j,cj,(row j).mp bj⟩)
  have pass (u : X) (au : Q a u) : Q u c ↔ Q a c :=
    mt_mate_same sym rotate d (rb_shift_meet sym (sym _ _ au) d.1) c off
  have ac : Q a c := by
    rcases d.2.2.2.2.2.2 c with ca|cb|q
    · exact sym _ _ ca
    · exact (p.2.1 ((row c).mp (sym _ _ cb))).elim
    have ra : Radial Q a c := .inr (by
      rintro ⟨j,aj,cj⟩
      exact q a (.inl rfl) (sym _ _ ((pass j aj).mp (sym _ _ cj))))
    rcases d.2.2.2.2.2.1 _ ra with ca|cb
    · exact sym _ _ ((ca a).mpr d.1)
    exact (d.2.2.1 (mt_mate_loop sym cb p.1)).elim
  exact sym _ _ ((pass t at').mpr ac)

/-- Loop rows determine their non-loop partners by the axis dichotomy.
The reverse direction uses the comparison transport above. -/
theorem mt_mate_unique (sym : ∀ x y, Q x y → Q y x)
    (rotate : ∀ a b, mt_st_dir Q a b → ∃ T, mt_st_rot Q T ∧ ∀ x y, T x y → ¬ Same Q a x y)
    (row : SameRow Q x w)
    (p : mt_st_dir Q x y ∨ mt_st_dir Q y x)
    (q : mt_st_dir Q w z ∨ mt_st_dir Q z w) : SameRow Q y z := by
  rcases p with p|p <;> rcases q with q|q
  · have rz : Radial Q x z := .inr (by
      rintro ⟨t,xt,zt⟩
      exact q.2.2.2.2.1 ⟨t,(row t).mp xt,zt⟩)
    have zy := (p.2.2.2.2.2.1 _ rz).resolve_left fun zx =>
      q.2.2.1 (mt_mate_loop sym (fun t => (zx t).symm) p.1)
    exact fun t => (zy t).symm
  · exact (q.2.2.1 (mt_mate_loop sym row p.1)).elim
  · exact (p.2.2.1 (mt_mate_loop sym (fun t => (row t).symm) q.1)).elim
  exact fun t => ⟨mt_mate_transfer sym rotate p q row t,
    mt_mate_transfer sym rotate q p (fun v => (row v).symm) t⟩

/-- The mate relation is symmetric, fixed-point-free and single valued
up to incidence rows, including when the input changes its name. -/
theorem mt_mates (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b))
    (rotate : ∀ a b, mt_st_dir Q a b → ∃ T, mt_st_rot Q T ∧ ∀ x y, T x y → ¬ Same Q a x y) :
    ∃ pair : X → X → Prop, (∀ x, ∃ y, pair x y) ∧
      (∀ x y, pair x y → pair y x) ∧
      (∀ x y z, pair x y → pair x z → SameRow Q y z) ∧
      (∀ x w y z, SameRow Q x w → pair x y → pair w z → SameRow Q y z) ∧
      (∀ x y, pair x y → ¬ SameRow Q x y) := by
  refine ⟨fun x y => mt_st_dir Q x y ∨ mt_st_dir Q y x,?_,
    fun _ _ p => p.elim Or.inr Or.inl,
    fun _ _ _ => mt_mate_unique sym rotate (fun _ => Iff.rfl),
    fun _ _ _ _ => mt_mate_unique sym rotate,?_⟩
  · intro x
    obtain ⟨a,b,d,h⟩ := cover x
    rcases h with rfl|rfl
    · exact ⟨b,.inl d⟩
    exact ⟨a,.inr d⟩
  rintro x y (p|p) row
  · exact p.2.1 ((row x).mp p.1)
  exact p.2.1 ((row y).mpr p.1)

end

/-! ## ReturnMeetRoute -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f a b d h k l m x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {M N : X → X → Prop}
variable {T : X → X → Prop}
variable {g : X}

/-- Any target reading can be reached while preserving the other
direction. The number of steps is zero, one or two. -/
theorem mt_route (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b) (r : mt_st_rot Q M)
    (move : ∀ x y, M x y → ¬ Same Q a x y)
    (keep : ∀ x y, M x y → Same Q f x y) (x t : X) :
    ∃ T z, Generation.Parallel Q T ∧ T x z ∧ Same Q a z t ∧ Same Q f x z := by
  obtain ⟨y,xy⟩ := r.1.total x
  obtain ⟨z,yz⟩ := r.1.total y
  rcases mt_visit sym d r move xy yz t with h|h|h
  · exact ⟨Eq,x,⟨fun v => ⟨v,rfl⟩,fun v => ⟨v,rfl⟩,by
      rintro _ _ _ _ _ _ rfl rfl
      exact Iff.rfl⟩,rfl,h,fun _ _ => Iff.rfl⟩
  · exact ⟨M,y,r.1,xy,h,keep _ _ xy⟩
  exact ⟨_,z,(mt_join sym r r).1,⟨y,xy,yz⟩,h,
    fun t rt => (keep _ _ xy _ rt).trans (keep _ _ yz t rt)⟩

theorem mt_restore (sym : ∀ x y, Q x y → Q y x)
    (m : Generation.Parallel Q M) (xy : M x y) (uv : M u v) (s : SameRow Q y v) :
    SameRow Q x u := by
  have back : Generation.Parallel Q (fun x y => M y x) :=
    ⟨m.onto,m.total,fun n l p => (m.compare n l p).symm⟩
  exact dc_parallel_row sym back xy uv s

/-- Transport a pair of identical readings back to the reference,
where the isolated return chooses a single label. -/
theorem mt_single (sym : ∀ x y, Q x y → Q y x) (ab : mt_st_dir Q a b) (fg : mt_st_dir Q f g)
    (isolate : ∀ x, Same Q a e x → Same Q f e x → x=e)
    (r : mt_st_rot Q M) (move : ∀ x y, M x y → ¬ Same Q a x y)
    (keep : ∀ x y, M x y → Same Q f x y)
    (s : mt_st_rot Q N) (swing : ∀ x y, N x y → ¬ Same Q f x y)
    (hold : ∀ x y, N x y → Same Q a x y)
    (p : Same Q a x y) (q : Same Q f x y) : SameRow Q x y := by
  obtain ⟨_,u,m,xu,ue,_⟩ := mt_route sym ab r move keep x e
  obtain ⟨v,yv⟩ := m.total y
  obtain ⟨_,w,n,uw,we,uw'⟩ := mt_route sym fg s swing hold u e
  obtain ⟨z,vz⟩ := n.total v
  have lift {k : X} (nk : ¬ Origin Q k) (h : Same Q k x y) : Same Q k w z :=
    (n.compare nk uw vz).mp ((m.compare nk xu yv).mp h)
  have ew : Same Q a e w := fun t rt => (ue _ rt).symm.trans (uw' t rt)
  have eq := isolate w ew (fun t rt => (we _ rt).symm)
  have ez := isolate z (fun t rt => (ew t rt).trans (lift (fun h => h a ab.1) p t rt))
    (fun t rt => (we t rt).symm.trans (lift (fun h => h f fg.1) q t rt))
  apply mt_restore sym m xu yv
  apply mt_restore sym n uw vz
  subst z
  subst w
  exact fun _ => Iff.rfl

end

/-! ## ReturnMeetNine -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f a b c d h i j k x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {M N : X → X → Prop}
variable {T : X → X → Prop}
variable {g : X}

theorem mt_separate (xv : Same Q a x v) (yw : Same Q a y w) (ne : ¬ Same Q a v w) :
    ¬ SameRow Q x y :=
  fun row => ne fun t rt => (xv t rt).symm.trans ((row t).trans (yw t rt))

/-- The independently movable projections give three by three
different cells. A fixed-point-free pairing of these nine rows
is impossible. The labels themselves need not be separated. -/
theorem mt_nine (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b))
    (rotate : ∀ a b, mt_st_dir Q a b → ∃ T, mt_st_rot Q T ∧ ∀ x y, T x y → ¬ Same Q a x y)
    (ab : mt_st_dir Q a b) (fg : mt_st_dir Q f g)
    (isolate : ∀ x, Same Q a e x → Same Q f e x → x=e)
    (r : mt_st_rot Q M) (move : ∀ x y, M x y → ¬ Same Q a x y)
    (keep : ∀ x y, M x y → Same Q f x y)
    (s : mt_st_rot Q N) (swing : ∀ x y, N x y → ¬ Same Q f x y)
    (hold : ∀ x y, N x y → Same Q a x y) : False := by
  obtain ⟨u,eu⟩ := r.1.total e
  obtain ⟨v,uv⟩ := r.1.total u
  obtain ⟨w,ew⟩ := s.1.total e
  obtain ⟨t,wt⟩ := s.1.total w
  obtain ⟨p01,p02,p12⟩ := mt_distinct sym ab r move eu uv
  obtain ⟨q01,q02,q12⟩ := mt_distinct sym fg s swing ew wt
  have cell (i j : X) : ∃ z, Same Q a z i ∧ Same Q f z j := by
    obtain ⟨_,z,_,_,zi,jz⟩ := mt_route sym ab r move keep j i
    exact ⟨z,zi,fun t rt => (jz t rt).symm⟩
  have pair {x y i j : X} (xi : Same Q a i x) (yj : Same Q f j x)
      (ai : Same Q a y i) (bj : Same Q f y j) : SameRow Q x y :=
    mt_single sym ab fg isolate r move keep s swing hold
      (fun t rt => (xi t rt).symm.trans (ai t rt).symm)
      (fun t rt => (yj t rt).symm.trans (bj t rt).symm)
  obtain ⟨z00,a00,b00⟩ := cell e e
  obtain ⟨z01,a01,b01⟩ := cell e w
  obtain ⟨z02,a02,b02⟩ := cell e t
  obtain ⟨z10,a10,b10⟩ := cell u e
  obtain ⟨z11,a11,b11⟩ := cell u w
  obtain ⟨z12,a12,b12⟩ := cell u t
  obtain ⟨z20,a20,b20⟩ := cell v e
  obtain ⟨z21,a21,b21⟩ := cell v w
  obtain ⟨z22,a22,b22⟩ := cell v t
  obtain ⟨link,total,flip,one,respect,apart⟩ := mt_mates sym cover rotate
  refine mt_odd (a:=z00) (b:=z01) (c:=z02) (d:=z10) (f:=z11) (g:=z12) (h:=z20) (i:=z21) (j:=z22)
    link total flip one respect apart ?_ ?_
  · intro x
    rcases mt_visit sym ab r move eu uv x with h|h|h <;>
      rcases mt_visit sym fg s swing ew wt x with k|k|k
    · exact .inl (pair h k a00 b00)
    · exact .inr (.inl (pair h k a01 b01))
    · exact .inr (.inr (.inl (pair h k a02 b02)))
    · exact .inr (.inr (.inr (.inl (pair h k a10 b10))))
    · exact .inr (.inr (.inr (.inr (.inl (pair h k a11 b11)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (pair h k a12 b12))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (pair h k a20 b20)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (pair h k a21 b21))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (pair h k a22 b22))))))))
  exact ⟨mt_separate b00 b01 q01,
    mt_separate b00 b02 q02,
    mt_separate a00 a10 p01,
    mt_separate a00 a11 p01,
    mt_separate a00 a12 p01,
    mt_separate a00 a20 p02,
    mt_separate a00 a21 p02,
    mt_separate a00 a22 p02,
    mt_separate b01 b02 q12,
    mt_separate a01 a10 p01,
    mt_separate a01 a11 p01,
    mt_separate a01 a12 p01,
    mt_separate a01 a20 p02,
    mt_separate a01 a21 p02,
    mt_separate a01 a22 p02,
    mt_separate a02 a10 p01,
    mt_separate a02 a11 p01,
    mt_separate a02 a12 p01,
    mt_separate a02 a20 p02,
    mt_separate a02 a21 p02,
    mt_separate a02 a22 p02,
    mt_separate b10 b11 q01,
    mt_separate b10 b12 q02,
    mt_separate a10 a20 p12,
    mt_separate a10 a21 p12,
    mt_separate a10 a22 p12,
    mt_separate b11 b12 q12,
    mt_separate a11 a20 p12,
    mt_separate a11 a21 p12,
    mt_separate a11 a22 p12,
    mt_separate a12 a20 p12,
    mt_separate a12 a21 p12,
    mt_separate a12 a22 p12,
    mt_separate b20 b21 q01,
    mt_separate b20 b22 q02,
    mt_separate b21 b22 q12⟩

end

/-! ## ReturnMeetStillAnswers -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {a b d h i j m x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {M : X → X → Prop}
variable {T U V : X → X → Prop}

theorem mt_st_quiet (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (off : ¬ Q x a) (sil : ¬ Q x b) : sx_quiet Q a x := by
  intro t rt xt
  rcases d.2.2.2.2.2.1 t rt with row|row
  · exact off (sym _ _ ((row x).mp (sym _ _ xt)))
  exact sil (sym _ _ ((row x).mp (sym _ _ xt)))

theorem mt_st_same (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (xa : Q x a ↔ Q y a) (xb : Q x b ↔ Q y b) : Same Q a x y := by
  intro t rt
  have go {i} (r : SameRow Q t i) (v : Q x i ↔ Q y i) : Q x t ↔ Q y t :=
    ⟨fun h => sym _ _ ((r y).mpr (sym _ _ (v.mp (sym _ _ ((r x).mp (sym _ _ h)))))),
     fun h => sym _ _ ((r x).mpr (sym _ _ (v.mpr (sym _ _ ((r y).mp (sym _ _ h))))))⟩
  exact (d.2.2.2.2.2.1 t rt).elim (fun h => go h xa) (fun h => go h xb)

theorem mt_st_disjoint (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (xa : Q x a) (xb : Q x b) : False :=
  d.2.2.2.2.1 ⟨x,sym _ _ xa,sym _ _ xb⟩

theorem mt_st_both (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (xb : Q x b) (yb : Q y b) : Same Q a x y :=
  mt_st_same sym d ⟨fun h => (mt_st_disjoint sym d h xb).elim,
    fun h => (mt_st_disjoint sym d h yb).elim⟩ ⟨fun _ => yb,fun _ => xb⟩

theorem mt_st_class (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b) (u : X) :
    ∃ T : X → Prop, (T=(fun x => Q x a) ∨ T=(fun x => Q x b) ∨ T=sx_quiet Q a) ∧
      ∀ x, Same Q a u x ↔ T x := by
  rcases d.2.2.2.2.2.2 u with ua|ub|qu
  · exact ⟨_,.inl rfl,fun _ => ⟨fun h => (h a (.inl rfl)).mp ua,rb_shift_meet sym ua⟩⟩
  · exact ⟨_,.inr (.inl rfl),fun _ => ⟨fun h => (h b (.inr d.2.2.2.2.1)).mp ub,mt_st_both sym d ub⟩⟩
  exact ⟨_,.inr (.inr rfl),fun _ => ⟨fun h i ri xi => qu _ ri ((h i ri).mpr xi),
    fun qx i ri => ⟨fun ui => (qu _ ri ui).elim,fun xi => (qx _ ri xi).elim⟩⟩⟩

theorem mt_st_permute (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (m : Generation.Parallel Q M) :
    ∃ U V W : X → Prop, U ≠ V ∧ U ≠ W ∧ V ≠ W ∧
    (U=(fun x => Q x a) ∨ U=(fun x => Q x b) ∨ U=sx_quiet Q a) ∧
    (V=(fun x => Q x a) ∨ V=(fun x => Q x b) ∨ V=sx_quiet Q a) ∧
    (W=(fun x => Q x a) ∨ W=(fun x => Q x b) ∨ W=sx_quiet Q a) ∧
      ∀ x y, M x y → (Q x a ↔ U y) ∧ (Q x b ↔ V y) ∧ (sx_quiet Q a x ↔ W y) := by
  obtain ⟨t,bt⟩ := d.2.2.2.1
  have tb := sym _ _ bt
  obtain ⟨u,au⟩ := m.total a
  obtain ⟨v,tv⟩ := m.total t
  obtain ⟨w,bw⟩ := m.total b
  obtain ⟨U,r,h⟩ := mt_st_class sym d u
  obtain ⟨V,s,i⟩ := mt_st_class sym d v
  obtain ⟨W,p,j⟩ := mt_st_class sym d w
  have na : ¬ Origin Q a := fun z => z a d.1
  have qb := mt_st_quiet sym d d.2.1 d.2.2.1
  have map (x y : X) (xy : M x y) :
      (Q x a ↔ U y) ∧ (Q x b ↔ V y) ∧ (sx_quiet Q a x ↔ W y) := by
    refine ⟨Iff.trans ?_ ((m.compare na au xy).trans (h y)),
      Iff.trans ?_ ((m.compare na tv xy).trans (i y)),
      Iff.trans ?_ ((m.compare na bw xy).trans (j y))⟩
    · exact ⟨rb_shift_meet sym d.1,fun h => (h _ (.inl rfl)).mp d.1⟩
    · exact ⟨mt_st_both sym d tb,fun h => (h b (.inr d.2.2.2.2.1)).mp tb⟩
    exact ⟨fun qx t rt => ⟨fun z => (qb _ rt z).elim,fun z => (qx _ rt z).elim⟩,
      fun h t rt xt => qb t rt ((h _ rt).mpr xt)⟩
  have u0 := map _ _ au
  have v0 := map _ _ tv
  refine ⟨U,V,W,?_,?_,?_,r,s,p,map⟩
  · intro eq
    exact mt_st_disjoint sym d d.1 (u0.2.1.mpr (eq ▸ u0.1.mp d.1))
  · intro eq
    exact (u0.2.2.mpr (eq ▸ u0.1.mp d.1)) a (.inl rfl) d.1
  intro eq
  exact (v0.2.2.mpr (eq ▸ v0.2.1.mp tb)) b (.inr d.2.2.2.2.1) tb

end

/-! ## ReturnMeetStillCycle -/
section
variable {X : Type} {Q : X → X → Prop}
variable {a b d h m x y z u v t : X}
open NativeIncidencePlane (Same)
variable {M : X → X → Prop}
variable {U V : X → X → Prop}

/-- Squaring removes every transposition simultaneously. -/
theorem mt_st_square (sym : ∀ x y, Q x y → Q y x) (m : Generation.Parallel Q M) :
    mt_st_rot Q (Chain M M) := by
  refine ⟨chain_parallel m m,?_⟩
  intro a b d
  obtain ⟨U,V,W,uv,uw,vw,r,s,t,h⟩ := mt_st_permute sym d m
  rcases r with rfl|rfl|rfl <;> rcases s with rfl|rfl|rfl <;> rcases t with rfl|rfl|rfl
  all_goals try first | exact (uv rfl).elim | exact (uw rfl).elim | exact (vw rfl).elim
  · left
    rintro x y ⟨z,xz,zy⟩
    exact mt_st_same sym d ((h _ _ xz).1.trans (h _ _ zy).1)
      ((h _ _ xz).2.1.trans (h _ _ zy).2.1)
  · left
    rintro x y ⟨z,xz,zy⟩
    exact mt_st_same sym d ((h _ _ xz).1.trans (h _ _ zy).1)
      ((h _ _ xz).2.1.trans (h _ _ zy).2.2)
  · left
    rintro x y ⟨z,xz,zy⟩
    exact mt_st_same sym d ((h _ _ xz).1.trans (h _ _ zy).2.1)
      ((h _ _ xz).2.1.trans (h _ _ zy).1)
  · right
    right
    rintro x y ⟨z,xz,zy⟩
    exact ⟨(h _ _ xz).1.trans (h _ _ zy).2.1,
      (h _ _ xz).2.1.trans (h _ _ zy).2.2,(h _ _ xz).2.2.trans (h _ _ zy).1⟩
  · right
    left
    rintro x y ⟨z,xz,zy⟩
    exact ⟨(h _ _ xz).1.trans (h _ _ zy).2.2,
      (h _ _ xz).2.1.trans (h _ _ zy).1,(h _ _ xz).2.2.trans (h _ _ zy).2.1⟩
  left
  rintro x y ⟨z,xz,zy⟩
  exact mt_st_same sym d ((h _ _ xz).1.trans (h _ _ zy).2.2)
    ((h _ _ xz).2.1.trans (h _ _ zy).2.1)

/-- A change of answer anywhere excludes a fixed answer everywhere
on the same direction. -/
theorem mt_st_mobile (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (m : mt_st_rot Q M) (uv : M u v) (h : ¬ Same Q a u v) :
    ∀ x y, M x y → ¬ Same Q a x y := by
  intro x y xy p
  have r := p a (.inl rfl)
  have s := p b (.inr d.2.2.2.2.1)
  rcases m.2 a b d with g|g|g
  · exact h (g _ _ uv)
  · obtain ⟨ab,bq,qa⟩ := g x y xy
    rcases d.2.2.2.2.2.2 x with xa|xb|q
    · exact mt_st_disjoint sym d (r.mp xa) (ab.mp xa)
    · exact bq.mp xb _ (.inr d.2.2.2.2.1) (s.mp xb)
    exact q _ (.inl rfl) (r.mpr (qa.mp q))
  obtain ⟨aq,ba,qb⟩ := g x y xy
  rcases d.2.2.2.2.2.2 x with xa|xb|q
  · exact aq.mp xa _ (.inl rfl) (r.mp xa)
  · exact mt_st_disjoint sym d (ba.mp xb) (s.mp xb)
  exact q _ (.inr d.2.2.2.2.1) (s.mpr (qb.mp q))

end

/-! ## ReturnLocalTwist -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {d h k m x y z w u v t : X}
variable {D : X → X → Prop}
variable {r : X}

/-- Change the second argument by a symmetry. Symmetry of the resulting
    comparison is the adjoint test for that motion. -/
theorem lm_adjoint (sy : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D) :
    (∀ x y, ProbeHit Q D x y → ProbeHit Q D y x) ↔
      ∀ x y u v, D x u → D y v → (Q x v ↔ Q u y) := by
  constructor
  · intro t x y u v xu yv
    exact (rb_hit sy d yv x).symm.trans
      ((Iff.intro (t x y) (t y x)).trans ((rb_hit sy d xu y).trans ⟨sy _ _,sy _ _⟩))
  intro t x y hit
  obtain ⟨u,xu⟩ := d.1.1 x
  obtain ⟨v,yv⟩ := d.1.1 y
  exact ⟨u,xu,sy _ _ ((t _ _ _ _ xu yv).mp ((rb_hit sy d yv x).mp hit))⟩

/-- Applying the motion to one argument a second time restores
    every comparison, before any point coordinates are available. -/
theorem lm_undo (sy : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D)
    (ty : ∀ x y, ProbeHit Q D x y → ProbeHit Q D y x)
    (yv : D y v) (x : X) : ProbeHit Q D x v ↔ Q x y := by
  obtain ⟨u,xu⟩ := d.1.1 x
  obtain ⟨w,vw⟩ := d.1.1 v
  exact (rb_hit sy d vw x).trans (((lm_adjoint sy d).mp ty x v u w xu vw).trans
    (d.2.2 xu yv).symm)

theorem lm_iv (sy : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D)
    (ty : ∀ x y, ProbeHit Q D x y → ProbeHit Q D y x)
    (xy : D x y) (yz : D y z) : SameRow Q z x := by
  intro w
  exact (Iff.intro (sy z w) (sy w z)).trans ((rb_hit sy d yz w).symm.trans
    ((lm_undo sy d ty xy w).trans ⟨sy _ _,sy _ _⟩))

theorem lm_twist_row (sy : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D) :
    SameRow (ProbeHit Q D) x y ↔ SameRow Q x y := by
  constructor
  · intro r z
    obtain ⟨u,uz⟩ := d.1.2.1 z
    exact (rb_hit sy d uz x).symm.trans ((r u).trans (rb_hit sy d uz y))
  intro r z
  obtain ⟨u,zu⟩ := d.1.1 z
  exact (rb_hit sy d zu x).trans ((r u).trans (rb_hit sy d zu y).symm)

theorem lm_twist_ray (sy : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D) :
    Radial (ProbeHit Q D) x y ↔ Radial Q x y := by
  apply or_congr Iff.rfl
  apply not_congr
  constructor
  · rintro ⟨z,xz,yz⟩
    obtain ⟨u,zu⟩ := d.1.1 z
    exact ⟨u,(rb_hit sy d zu x).mp xz,(rb_hit sy d zu y).mp yz⟩
  rintro ⟨z,xz,yz⟩
  obtain ⟨u,uz⟩ := d.1.2.1 z
  exact ⟨u,⟨z,uz,xz⟩,⟨z,uz,yz⟩⟩

theorem lm_twist_pair (sy : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D) :
    sc_pair (ProbeHit Q D) D D := by
  have al (k x) : Aligned (ProbeHit Q D) k x ↔ Aligned Q k x :=
    exists_congr fun _ => and_congr (lm_twist_ray sy d) (lm_twist_row sy d)
  have m : LineMotion (ProbeHit Q D) D :=
    ⟨d.1.1,d.1.2.1,fun h k => (al k _).trans ((d.1.2.2 h k).trans (al k _).symm)⟩
  refine ⟨m,m,?_⟩
  intro x y u v xu yv
  obtain ⟨w,vw⟩ := d.1.1 v
  exact (rb_hit sy d yv x).trans ((d.2.2 xu vw).trans (rb_hit sy d vw u).symm)

end

/-! ## ReturnStillRotation -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {a b d h i j k l m x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {M N : X → X → Prop}
variable {G T U V : X → X → Prop}

/-- Reflection follows for each occupied ternary partition,
even when other partitions are only preserved forwards. -/
theorem still_compare (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (m : pmx_map Q M) (xu : M x u) (yv : M y v) :
    Same Q a x y ↔ Same Q a u v := by
  have k : ¬ Origin Q a := fun n => n a d.1
  refine ⟨m.2.2 k xu yv,?_⟩
  intro p
  obtain ⟨t,bt⟩ := d.2.2.2.1
  have tb := sym _ _ bt
  have qb := mt_st_quiet sym d d.2.1 d.2.2.1
  have cover (i : X) : Same Q a i a ∨ Same Q a i b ∨ Same Q a i t :=
    (d.2.2.2.2.2.2 i).elim (fun ia => .inl (rb_shift_meet sym ia d.1))
      (fun z => .inr (z.elim (fun ib => .inr (mt_st_both sym d ib tb))
        (fun qi => .inl (mt_equal sym d (.inr (.inr ⟨qi,qb⟩))))))
  have ab : ¬ Same Q a a b := fun h => d.2.1 ((h _ (.inl rfl)).mp d.1)
  have at' : ¬ Same Q a a t := fun h => mt_st_disjoint sym d ((h _ (.inl rfl)).mp d.1) tb
  have bt' : ¬ Same Q a b t := fun h => d.2.2.1 ((h _ (.inr d.2.2.2.2.1)).mpr tb)
  have nn : ¬¬ Same Q a x y := fun bad =>
    pmr_three (Same Q a) (fun h i ri => (h i ri).symm)
      (fun h j i ri => (h i ri).trans (j i ri)) cover ab at' bt' m.2.1
      (fun l r => m.2.2 k l r) xu yv bad p
  obtain ⟨T,choice,r⟩ := mt_st_class sym d x
  apply (r y).mpr
  have test : ¬¬ T y := fun neg => nn fun s => neg ((r y).mp s)
  rcases choice with rfl|rfl|rfl
  · rcases d.2.2.2.2.2.2 y with h|h|h
    · exact h
    · exact (test fun z => mt_st_disjoint sym d z h).elim
    exact (test (h a (.inl rfl))).elim
  · rcases d.2.2.2.2.2.2 y with h|h|h
    · exact (test (mt_st_disjoint sym d h)).elim
    · exact h
    exact (test (h b (.inr d.2.2.2.2.1))).elim
  exact fun i ri yi => test fun off => off i ri yi

/-- Only the forward displacement law is used on arbitrary directions. -/
def still_rot (Q M : X → X → Prop) :=
  pmx_map Q M ∧ ∀ a b, mt_st_dir Q a b →
    (∀ x y, M x y → Same Q a x y) ∨
    (∀ x y, M x y → (Q x a ↔ Q y b) ∧ (Q x b ↔ sx_quiet Q a y) ∧
      (sx_quiet Q a x ↔ Q y a)) ∨
    (∀ x y, M x y → (Q x a ↔ sx_quiet Q a y) ∧ (Q x b ↔ Q y a) ∧
      (sx_quiet Q a x ↔ Q y b))

theorem still_permute (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (m : pmx_map Q M) :
    ∃ U V W : X → Prop, U ≠ V ∧ U ≠ W ∧ V ≠ W ∧
    (U=(fun x => Q x a) ∨ U=(fun x => Q x b) ∨ U=sx_quiet Q a) ∧
    (V=(fun x => Q x a) ∨ V=(fun x => Q x b) ∨ V=sx_quiet Q a) ∧
    (W=(fun x => Q x a) ∨ W=(fun x => Q x b) ∨ W=sx_quiet Q a) ∧
      ∀ x y, M x y → (Q x a ↔ U y) ∧ (Q x b ↔ V y) ∧ (sx_quiet Q a x ↔ W y) := by
  obtain ⟨t,bt⟩ := d.2.2.2.1
  have tb := sym _ _ bt
  obtain ⟨u,au⟩ := m.1 a
  obtain ⟨v,tv⟩ := m.1 t
  obtain ⟨w,bw⟩ := m.1 b
  obtain ⟨U,r,h⟩ := mt_st_class sym d u
  obtain ⟨V,s,i⟩ := mt_st_class sym d v
  obtain ⟨W,p,j⟩ := mt_st_class sym d w
  have qb := mt_st_quiet sym d d.2.1 d.2.2.1
  have map (x y : X) (xy : M x y) :
      (Q x a ↔ U y) ∧ (Q x b ↔ V y) ∧ (sx_quiet Q a x ↔ W y) := by
    refine ⟨Iff.trans ?_ ((still_compare sym d m au xy).trans (h y)),
      Iff.trans ?_ ((still_compare sym d m tv xy).trans (i y)),
      Iff.trans ?_ ((still_compare sym d m bw xy).trans (j y))⟩
    · exact ⟨rb_shift_meet sym d.1,fun h => (h _ (.inl rfl)).mp d.1⟩
    · exact ⟨mt_st_both sym d tb,fun h => (h b (.inr d.2.2.2.2.1)).mp tb⟩
    exact ⟨fun qx t rt => ⟨fun z => (qb _ rt z).elim,fun z => (qx _ rt z).elim⟩,
      fun h t rt xt => qb t rt ((h _ rt).mpr xt)⟩
  have u0 := map _ _ au
  have v0 := map _ _ tv
  refine ⟨U,V,W,?_,?_,?_,r,s,p,map⟩
  · intro eq
    exact mt_st_disjoint sym d d.1 (u0.2.1.mpr (eq ▸ u0.1.mp d.1))
  · intro eq
    exact (u0.2.2.mpr (eq ▸ u0.1.mp d.1)) a (.inl rfl) d.1
  intro eq
  exact (v0.2.2.mpr (eq ▸ v0.2.1.mp tb)) b (.inr d.2.2.2.2.1) tb

theorem still_square (sym : ∀ x y, Q x y → Q y x) (m : pmx_map Q M) :
    still_rot Q (Chain M M) := by
  refine ⟨pmx_join m m,?_⟩
  intro a b d
  obtain ⟨U,V,W,uv,uw,vw,r,s,t,h⟩ := still_permute sym d m
  rcases r with rfl|rfl|rfl <;> rcases s with rfl|rfl|rfl <;> rcases t with rfl|rfl|rfl
  all_goals try first | exact (uv rfl).elim | exact (uw rfl).elim | exact (vw rfl).elim
  · left
    rintro x y ⟨z,xz,zy⟩
    exact mt_st_same sym d ((h _ _ xz).1.trans (h _ _ zy).1)
      ((h _ _ xz).2.1.trans (h _ _ zy).2.1)
  · left
    rintro x y ⟨z,xz,zy⟩
    exact mt_st_same sym d ((h _ _ xz).1.trans (h _ _ zy).1)
      ((h _ _ xz).2.1.trans (h _ _ zy).2.2)
  · left
    rintro x y ⟨z,xz,zy⟩
    exact mt_st_same sym d ((h _ _ xz).1.trans (h _ _ zy).2.1)
      ((h _ _ xz).2.1.trans (h _ _ zy).1)
  · right
    right
    rintro x y ⟨z,xz,zy⟩
    exact ⟨(h _ _ xz).1.trans (h _ _ zy).2.1,
      (h _ _ xz).2.1.trans (h _ _ zy).2.2,(h _ _ xz).2.2.trans (h _ _ zy).1⟩
  · right
    left
    rintro x y ⟨z,xz,zy⟩
    exact ⟨(h _ _ xz).1.trans (h _ _ zy).2.2,
      (h _ _ xz).2.1.trans (h _ _ zy).1,(h _ _ xz).2.2.trans (h _ _ zy).2.1⟩
  left
  rintro x y ⟨z,xz,zy⟩
  exact mt_st_same sym d ((h _ _ xz).1.trans (h _ _ zy).2.2)
    ((h _ _ xz).2.1.trans (h _ _ zy).2.1)

theorem still_mobile (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (m : still_rot Q M) (uv : M u v) (h : ¬ Same Q a u v) :
    ∀ x y, M x y → ¬ Same Q a x y := by
  intro x y xy p
  have r := p a (.inl rfl)
  have s := p b (.inr d.2.2.2.2.1)
  rcases m.2 a b d with g|g|g
  · exact h (g _ _ uv)
  · obtain ⟨ab,bq,qa⟩ := g x y xy
    rcases d.2.2.2.2.2.2 x with xa|xb|q
    · exact mt_st_disjoint sym d (r.mp xa) (ab.mp xa)
    · exact bq.mp xb _ (.inr d.2.2.2.2.1) (s.mp xb)
    exact q _ (.inl rfl) (r.mpr (qa.mp q))
  obtain ⟨aq,ba,qb⟩ := g x y xy
  rcases d.2.2.2.2.2.2 x with xa|xb|q
  · exact aq.mp xa _ (.inl rfl) (r.mp xa)
  · exact mt_st_disjoint sym d (ba.mp xb) (s.mp xb)
  exact q _ (.inr d.2.2.2.2.1) (s.mpr (qb.mp q))

theorem still_exchange (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (m : pmx_map Q M) (ab : M a b) (ba : M b a) (xy : M x y) :
    (¬ Q x b → ¬ Q y b) ∧ (¬ Q x b → ¬ Same Q a x y) := by
  have qb := mt_st_quiet sym d d.2.1 d.2.2.1
  have nope (p : ¬ Q x b) : ¬ Q y b ∧ ¬ Same Q a x y := by
    rcases d.2.2.2.2.2.2 x with xa|xb|q
    · have by' := (still_compare sym d m ab xy).mp (rb_shift_meet sym d.1 xa)
      exact ⟨fun yb => d.2.2.1 ((by' b (.inr d.2.2.2.2.1)).mpr yb),
        fun h => d.2.1 ((by' a (.inl rfl)).mpr ((h a (.inl rfl)).mp xa))⟩
    · exact (p xb).elim
    have bx : Same Q a b x := fun t rt =>
      ⟨fun h => (qb _ rt h).elim,fun h => (q _ rt h).elim⟩
    have ya := ((still_compare sym d m ba xy).mp bx a (.inl rfl)).mp d.1
    exact ⟨mt_st_disjoint sym d ya,fun h => q _ (.inl rfl) ((h a (.inl rfl)).mpr ya)⟩
  exact ⟨fun h => (nope h).1,fun h => (nope h).2⟩

theorem still_product (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (m : pmx_map Q M) (ab : M a b) (ba : M b a)
    (n : pmx_map Q N) (tu : N t u) (ut : N u t)
    (tb : Q t b) (off : ¬ Q u b) :
    ∃ G, still_rot Q G ∧ ∀ x y, G x y → ¬ Same Q a x y := by
  obtain ⟨v,uv⟩ := m.1 u
  obtain ⟨w,vw⟩ := n.1 v
  obtain ⟨z,wz⟩ := m.1 w
  have wb : ¬ Q w b := fun hit =>
    (still_exchange sym d m ab ba uv).2 off
      ((still_compare sym d n ut vw).mpr (mt_st_both sym d tb hit))
  have zb := (still_exchange sym d m ab ba wz).1 wb
  have motion := still_square sym (pmx_join n m)
  have tz : Chain (Chain N M) (Chain N M) t z := ⟨v,⟨u,tu,uv⟩,w,vw,wz⟩
  exact ⟨_,motion,still_mobile sym d motion tz (fun h => zb ((h b (.inr d.2.2.2.2.1)).mp tb))⟩

end

/-! ## ReturnResidualFaithful -/
section
variable {X : Type} {Q : X → X → Prop}
variable {x y z w : X}
variable {D : X → X → Prop}
variable {M N : X → X → Prop}

/-- A single edge survives the two orders. Neither endpoint is marked. -/
def rs_edge (Q M N D : X → X → Prop) :=
  ∃ x y z w, Q x y ∧ Chain M D x z ∧ Chain D N y w ∧ Q z w

/-- Only common motions are tested against each other. -/
def rs_test (Q : X → X → Prop) :=
  ∀ M D, sc_pair Q M M → sc_pair Q D D → rs_edge Q M M D

end

/-! ## ReturnResidualNatural -/
section
variable {X : Type} {Q : X → X → Prop}
variable {a b d h i j k l x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}

/-- The order of a motion and a turn is invisible to all rows. -/
def rs_natural (Q D M : X → X → Prop) :=
  ∀ {x y u v t}, D x u → M x y → D y t → M u v → SameRow Q t v

theorem rs_compose {P T : X → X → Prop} (d : Bridge Q Q D)
    (p : sc_pair Q P T) (a : rs_natural Q D M) (b : rs_natural Q D P) :
    rs_natural Q D (Chain M P) := by
  rintro x y u v t xu ⟨i,xi,iy⟩ yt ⟨k,uk,kv⟩
  obtain ⟨j,ij⟩ := d.left i
  obtain ⟨l,jl⟩ := p.1.1 j
  have r := b ij iy yt jl
  have s := (ge_rows p jl kv).mp (a xu xi ij uk)
  exact fun w => (r w).trans (s w)

theorem rs_transfer {P T : X → X → Prop} (d : Bridge Q Q D)
    (p : sc_pair Q P T) (h : ∀ {x y z}, M x y → P x z → SameRow Q y z)
    (r : rs_natural Q D P) : rs_natural Q D M := by
  intro x y u v t xu xy yt uv
  obtain ⟨a,xa⟩ := p.1.1 x
  obtain ⟨b,ub⟩ := p.1.1 u
  obtain ⟨k,ak⟩ := d.left a
  have s := (ir_push_row d yt ak).mp (h xy xa)
  exact fun w => (s w).trans (((r xu xa ak ub) w).trans ((h uv ub w).symm))

end

/-! ## ReturnRigidLast -/
section
variable {X : Type} {Q : X → X → Prop}
variable {d x y z u v t : X}
variable {D : X → X → Prop}

theorem rr_row_copy (d : Bridge Q Q D) (xu : D x u) (yv : D y v)
    (r : SameRow Q x y) : SameRow Q u v := by
  intro t
  obtain ⟨z,zt⟩ := d.right t
  exact (d.edge xu zt).symm.trans ((r z).trans (d.edge yv zt))

end

/-! ## RowAreaObserve -/
section
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o w : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}
variable {L : X → X → X → Prop}

theorem rax_exists (w : rw_marked Q e o f M D P) :
    ∃ K L, rax_observe Q e K L :=
  ⟨_,_,rmv Q e o,(rax_admission w).mpr (raq_canonical w),fun _ _ _ => Iff.rfl,
    fun _ _ _ => Iff.rfl⟩

end

/-! ## ReturnOrbitObserve -/
section
variable {X : Type} {Q : X → X → Prop}
variable {h k m t : X}
variable {M N : X → X → Prop}

theorem ro_inverse (m : sc_pair Q M N) : sc_pair Q (Reverse M) (Reverse N) := by
  have rev {T} (t : LineMotion Q T) : LineMotion Q (Reverse T) :=
    ⟨t.2.1,t.1,fun h k => (t.2.2 h k).symm⟩
  exact ⟨rev m.1,rev m.2.1,fun h g => (m.2.2 h g).symm⟩

end

/-! ## ReturnMidReindex -/
section
variable {X : Type} {Q : X → X → Prop}
variable {a b k m x y z u v t : X}
variable {M N : X → X → Prop}
variable {R S U V : X → X → Prop}

theorem mi_line_join (a : LineMotion Q R) (b : LineMotion Q S) :
    LineMotion Q (Chain R S) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨y,xy⟩ := a.1 x
    obtain ⟨z,yz⟩ := b.1 y
    exact ⟨z,y,xy,yz⟩
  · intro z
    obtain ⟨y,yz⟩ := b.2.1 z
    obtain ⟨x,xy⟩ := a.2.1 y
    exact ⟨x,y,xy,yz⟩
  rintro x z ⟨y,xy,yz⟩ k
  exact (a.2.2 xy k).trans (b.2.2 yz k)

/-- A column change initially conjugates the second motion. -/
theorem mi_conjugate (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N)
    (t : sc_pair (ProbeHit Q M) U V) :
    sc_pair Q U (Chain (Chain (Reverse M) V) M) := by
  refine ⟨(mi_line sym m).mp t.1,mi_line_join
    (mi_line_join (ro_inverse m).1 ((mi_line sym m).mp t.2.1)) m.1,?_⟩
  rintro x y u v xu ⟨b,⟨a,ay,ab⟩,bv⟩
  exact (mi_read sym m ay).symm.trans ((t.2.2 xu ab).trans (mi_read sym m bv))

end

/-! ## ReturnTurnAction -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {a b h i j k m x y z u t : X}
open NativeIncidencePlane (Same)
variable {M N : X → X → Prop}
variable {s : X}
variable {r : X}

/-- Reversing a pair uses only its two onto clauses. -/
theorem tn_back (m : sc_pair Q M N) : sc_pair Q (Reverse M) (Reverse N) :=
  ⟨⟨m.1.2.1,m.1.1,fun h k => (m.1.2.2 h k).symm⟩,
    ⟨m.2.1.2.1,m.2.1.1,fun h k => (m.2.1.2.2 h k).symm⟩,
    fun a b => (m.2.2 a b).symm⟩

theorem tn_ray (m : sc_pair Q M N) (xi : M x i) (r : Radial Q k i) :
    Aligned Q k x :=
  (m.1.2.2 xi k).mpr ⟨i,r,fun _ => Iff.rfl⟩

theorem tn_same (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) (xi : M x i)
    (uj : M u j) (s : Same Q k x u) : Same Q k i j := by
  intro t rt
  obtain ⟨a,at'⟩ := m.2.1.2.1 t
  obtain ⟨b,rb,row⟩ := tn_ray (sc_swap sym m) at' rt
  have move (z : X) : Q z b ↔ Q z a :=
    ⟨fun h => sym _ _ ((row z).mp (sym _ _ h)),fun h => sym _ _ ((row z).mpr (sym _ _ h))⟩
  exact (m.2.2 xi at').symm.trans
    ((move x).symm.trans ((s b rb).trans ((move u).trans (m.2.2 uj at'))))

end

/-! ## IntrinsicRowsCarry -/
section
variable {X : Type} {Q : X → X → Prop}
variable {x t : X}
variable {Y : Type} {G : X → Y → Prop} {R : Y → Y → Prop}
variable {u v : Y}

theorem ir_carry_exists (d : Bridge Q R G) {H : X → Prop} {J : Y → Prop}
    (t : ∀ {x u}, G x u → (H x ↔ J u)) : (∃ x, H x) ↔ ∃ u, J u := by
  constructor
  · rintro ⟨x,v⟩
    obtain ⟨u,h⟩ := d.left x
    exact ⟨u,(t h).mp v⟩
  · rintro ⟨u,v⟩
    obtain ⟨x,h⟩ := d.right u
    exact ⟨x,(t h).mpr v⟩

end

/-! ## ReturnPolaritySum -/
section
variable {X : Type} {Q : X → X → Prop}
variable {o b z : X}
variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {O : Y}

/-- A change of presentation carrying the origin carries the entire
    other incidence relation, without any separation condition. -/
theorem po_carry (b : Bridge Q R G) (z : G o O) :
    Bridge (po_flip Q o) (po_flip R O) G :=
  ⟨b.left,b.right,fun dx dy => ir_carry_exists b fun dw =>
    and_congr (ir_carry_sum b dy dw z) (b.edge dx dw)⟩

end

/-! ## SymmetryCoreHalve -/
section
variable {X : Type} {Q : X → X → Prop}
variable {a b c h m x y u : X}
variable {M N : X → X → Prop}

/-- A square under composition, with the factor built from
    incidence motions commuting with the original motion. -/
def sc_factor (Q M T : X → X → Prop) :=
  ∃ H J, sc_pair Q H J ∧ (∀ x y, Chain H M x y ↔ Chain M H x y) ∧
    ∀ x y, T x y ↔ Chain H H x y

theorem sc_extend {T : X → X → Prop} (m : sc_pair Q M N) (sq : sc_factor Q M T) :
    sc_factor Q M (Chain (Chain T M) M) := by
  obtain ⟨H,J,h,move,rule⟩ := sq
  refine ⟨_,_,sc_join h m,?_,?_⟩
  · intro x y
    constructor
    · rintro ⟨a,p,ay⟩
      obtain ⟨b,xb,ba⟩ := (move _ _).mp p
      exact ⟨b,xb,a,ba,ay⟩
    rintro ⟨b,xb,a,ba,ay⟩
    exact ⟨a,(move _ _).mpr ⟨b,xb,ba⟩,ay⟩
  intro x y
  constructor
  · rintro ⟨c,⟨b,xb,bc⟩,cy⟩
    obtain ⟨a,xa,ab⟩ := (rule _ _).mp xb
    obtain ⟨u,au,uc⟩ := (move _ _).mp ⟨b,ab,bc⟩
    exact ⟨u,⟨a,xa,au⟩,c,uc,cy⟩
  rintro ⟨u,⟨a,xa,au⟩,c,uc,cy⟩
  obtain ⟨b,ab,bc⟩ := (move _ _).mpr ⟨u,au,uc⟩
  exact ⟨c,⟨b,(rule _ _).mpr ⟨a,xa,ab⟩,bc⟩,cy⟩

end

/-! ## SymmetryCorePair -/
section
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {a b h k m x y u v t : X}
variable {D : X → X → Prop}
variable {M N : X → X → Prop}

/-- Read the graph after applying the first half of any pair.
    A turn respects all those readings at once. -/
def sc_turn (Q D : X → X → Prop) :=
  (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧
    ∀ {x y u v}, D x u → D y v → ∀ M N, sc_pair Q M N →
      (ProbeHit Q M x y ↔ ProbeHit Q M u v)

theorem sc_pair_of (s : Equivalent Q (Links K)) (m : LinkedPair K M N) : sc_pair Q M N := by
  have back {T : X → X → Prop} (t : LineMotion (Links K) T) : LineMotion Q T :=
    ⟨t.1,t.2.1,fun h k => (aligned_change s k _).trans
      ((t.2.2 h k).trans (aligned_change s k _).symm)⟩
  exact ⟨back m.1,back m.2.1,fun a b => (s _ _).trans ((m.link a b).trans (s _ _).symm)⟩

end

/-! ## ReturnBasisTurn -/
section
variable {X : Type} {Q : X → X → Prop}
variable {x y u v : X}
variable {D : X → X → Prop}

theorem rb_turn_edge (sym : ∀ x y, Q x y → Q y x) (g : sc_turn Q D)
    (xu : D x u) (yv : D y v) : Q x y ↔ Q u v :=
  (rb_hit sym (sc_refl Q) (Eq.refl y) x).symm.trans
    ((g.2.2 xu yv _ _ (sc_refl Q)).trans (rb_hit sym (sc_refl Q) (Eq.refl v) u))

end

/-! ## SymmetryTrackFill -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a k x y : X}
open NativeIncidencePlane (Same)
variable {M : X → X → Prop}

/-- The displacement and its normalization refer to just the first
    mark and the silent point. All live residual rows keep their readings. -/
def sx_step (Q : X → X → Prop) (e o : X) :=
  ∃ M a, Generation.Parallel Q M ∧ M a o ∧ M o e ∧ Q a e ∧
    ∀ k, sx_quiet Q e k → ¬ Origin Q k → ∀ x y, M x y → Same Q k x y

end

/-! ## SymmetryTrackLayer -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a h k m x y z u t : X}
variable {M : X → X → Prop}

/-- All possible next answers. The silent point may be an
    endpoint but cannot serve as an intermediate direction. -/
def sx_next (Q : X → X → Prop) (S : X → Prop) (z : X) :=
  ∃ y, ¬ Origin Q y ∧ S y ∧ sx_quiet Q y z

/-- A positive iterate. The length is unspecified and there is
    no arithmetic on the points or on an external index. -/
def sx_layer (Q : X → X → Prop) (e : X) (S : X → Prop) :=
  ∀ P : (X → Prop) → Prop, P (sx_quiet Q e) → (∀ U, P U → P (sx_next Q U)) → P S

def sx_return (Q : X → X → Prop) (e : X) :=
  ∃ S, sx_layer Q e S ∧ S e ∧ ∀ x, S x → Aligned Q e x

theorem sx_reverse (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (m : sx_step Q e o)
    (h : sx_quiet Q e f) (nf : ¬ Origin Q f) :
    sx_quiet Q f e ∧ ¬ Aligned Q e f := by
  obtain ⟨M,a,_,ao,oe,ae,keep⟩ := m
  have quiet := keep f h nf o e oe
  have also := keep f h nf a o ao
  refine ⟨fun t rt et => zero t ((quiet t rt).mpr et),?_⟩
  intro al
  obtain ⟨t,rt,row⟩ := total_aligned_flip al
  have ta := (row a).mpr (sym _ _ ae)
  exact zero t ((also t rt).mp (sym _ _ ta))

theorem sx_live (ne : ¬ Origin Q e) (r : sx_return Q e) :
    ∃ f, ¬ Origin Q f ∧ sx_quiet Q e f := by
  obtain ⟨S,k,hit,_⟩ := r
  apply k (fun U => ∀ x, ¬ Origin Q x → U x → ∃ f, ¬ Origin Q f ∧ sx_quiet Q e f)
    (fun x nx z => ⟨x,nx,z⟩) _ e ne hit
  exact fun _ prev _ _ ⟨_,ny,hy,_⟩ => prev _ ny hy

/-- Layers alternately contain f and all points missed by f.
    A returning layer cannot contain f itself. -/
theorem sx_shorten (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (m : sx_step Q e o) (r : sx_return Q e)
    (nf : ¬ Origin Q f) (ef : sx_quiet Q e f) (fz : sx_quiet Q f z) :
    Aligned Q e z := by
  obtain ⟨back,away⟩ := sx_reverse sym zero m ef nf
  obtain ⟨S,k,_,all⟩ := r
  have run := k (fun U => U f ∨ ∀ y, sx_quiet Q f y → U y) (.inl ef) (by
    rintro U (u|u)
    · exact .inr fun y fy => ⟨f,nf,u,fy⟩
    exact .inl ⟨e,ne,u e back,ef⟩)
  exact all _ ((run.resolve_left (fun h => away (all _ h))) z fz)

end

/-! ## ReturnContactPath -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b h x z w : X}
variable {M N : X → X → Prop}

/-- Data for the origin argument. Only one return is needed. -/
def ct_axis (Q : X → X → Prop) (e o : X) :=
  sx_return Q e ∧ ∀ a, Radial Q e a → a=o ∨
    (∃ M N, sc_pair Q M N ∧ M e a) ∧ ∀ b, SameRow Q a b → b=a

theorem ct_partner (h : ct_axis Q e o) (r : Radial Q e x) :
    x=o ∨ ∃ M N, sc_pair Q M N ∧ M e x := (h.2 x r).imp id And.left

theorem ct_aligned (neq : e≠o) (h : ct_axis Q e o) (al : Aligned Q e x) :
    Radial Q e x := by
  obtain ⟨z,r,row⟩ := al
  rcases r with rfl|miss
  · exact .inl (((h.2 _ (.inl rfl)).resolve_left neq).2 _ row).symm
  exact .inr fun ⟨w,ew,xw⟩ => miss ⟨w,ew,(row w).mpr xw⟩

end

/-! ## ReturnContactTurn -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b m x y z : X}
variable {M N : X → X → Prop}

/-- One live quiet point supplies the direction outside the axis. -/
theorem ct_faithful {P R : X → X → Prop}
    (sym : ∀ x y, Q x y → Q y x) (live : ¬ Origin Q e) (neq : e≠o)
    (loc : ct_axis Q e o) (m : sc_pair Q M N) (p : sc_pair Q P R)
    (ea : M e a) (eb : P e b) (eq : SameRow Q a b)
    (xy : M x y) (xz : P x z) : SameRow Q y z := by
  obtain ⟨f,nf,q⟩ := sx_live live loc.1
  exact ge_determined sym (fun _ => ct_partner loc)
    (fun _ => ct_aligned neq loc) (ge_off sym nf q) m p ea eb eq xy xz

end

/-! ## ReturnEdgeContact -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f h z v : X}
variable {U : X → Prop}

/-- Read only the last transition of a positive walk. -/
theorem er_last {S : X → Prop} (h : sx_layer Q e S) (ne : ¬ Origin Q e) (se : S e) :
    ∃ f, ¬ Origin Q f ∧ sx_quiet Q f e ∧ ∀ z, sx_quiet Q f z → S z := by
  apply h (fun U => U e →
    ∃ f, ¬ Origin Q f ∧ sx_quiet Q f e ∧ ∀ z, sx_quiet Q f z → U z) _ _ se
  · exact fun ee => ⟨e,ne,ee,fun _ v => v⟩
  rintro U _ ⟨f,nf,uf,fe⟩
  exact ⟨f,nf,fe,fun _ v => ⟨f,nf,uf,v⟩⟩

end

/-! ## ReturnExcPaths -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e a h k x y z u v t : X}
variable {D : X → X → Prop}

theorem ex_transitive (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (xy : Aligned Q x y) (yz : Aligned Q y z) : Aligned Q x z := by
  obtain ⟨_,_,p,v⟩ := ex_orbit sym axes turn xy
  exact total_aligned_flip ((p.1.2.2 v z).mpr (total_aligned_flip yz))

theorem ex_along (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (xy : Aligned Q x y) (kx : sx_quiet Q k x) : sx_quiet Q k y := by
  obtain ⟨_,_,p,v⟩ := ex_orbit sym axes turn xy
  intro t r yt
  obtain ⟨u,ru,xu⟩ := (rb_contact_move (e:=k) sym p v).mpr ⟨t,r,yt⟩
  exact kx u ru xu

/-- Two consecutive silent projections must return to the original
    direction, even if the reference misses its own axis. -/
theorem ex_two (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (ne : ¬ Origin Q e) (ret : sx_return Q e)
    (ey : sx_quiet Q e y) (ky : sx_quiet Q k y) : Aligned Q e k := by
  have ye := ex_reverse sym axes turn ey
  have yk := ex_reverse sym axes turn ky
  have ny := ex_live ne axes turn y
  obtain ⟨S,r,_,endp⟩ := ret
  have alt := r (fun A => A y ∨ ∀ t, sx_quiet Q y t → A t) (.inl ey) (by
    rintro A (ay|part)
    · exact .inr fun t h => ⟨y,ny,ay,h⟩
    exact .inl ⟨e,ne,part e ye,ey⟩)
  apply endp
  rcases alt with sy|all
  · have al := total_aligned_flip (endp y sy)
    have self := ex_along sym axes turn al ey
    have ek := ex_reverse sym axes turn (ex_along sym axes turn al ky)
    exact r (fun A => A e ∧ A k) ⟨self,ek⟩
      (fun _ h => ⟨⟨e,ne,h.1,self⟩,⟨e,ne,h.1,ek⟩⟩) |>.2
  exact all k yk

end

/-! ## ReturnExcProjection -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b h k m x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {M : X → X → Prop}

/-- Bare displacement and the contact alternative. -/
def ex_shift (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  Generation.Parallel Q M ∧ M o e ∧
    ∀ x y, M x y → Q x e ∨ ∃ t, Radial Q e t ∧ Q y t

theorem ex_live_e (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M) : ¬ Origin Q e := by
  intro zero
  rcases step.2.2 _ _ step.2.1 with h|⟨t,_,h⟩
  · exact zero o (sym _ _ h)
  exact zero t h

/-- Incidence with e is exactly silence in the outgoing e projection. -/
theorem ex_contact_of (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (quiet : sx_quiet Q e f) :
    (∃ b, Q b e) ∧ ∀ x y, M x y → (Q x e ↔ sx_quiet Q e y) := by
  obtain ⟨m,_,alt⟩ := step
  obtain ⟨b,bf⟩ := m.onto f
  have be := (alt _ _ bf).resolve_right fun ⟨_,rt,ft⟩ => quiet _ rt ft
  have ne : ¬ Origin Q e := fun z => z _ (sym _ _ be)
  refine ⟨⟨b,be⟩,?_⟩
  intro x y xy
  exact ⟨fun xe t rt yt => quiet t rt
    (((m.compare ne xy bf).mp (rb_shift_meet sym xe be) t rt).mp yt),
    fun off => (alt _ _ xy).resolve_right fun ⟨_,rt,yt⟩ => off _ rt yt⟩

theorem ex_contact (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e) :
    (∃ b, Q b e) ∧ ∀ x y, M x y → (Q x e ↔ sx_quiet Q e y) := by
  obtain ⟨_,_,q⟩ := sx_live (ex_live_e sym step) ret
  exact ex_contact_of sym step q

theorem ex_decide (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e) (y : X) :
    (∃ t, Radial Q e t ∧ Q y t) ∨ sx_quiet Q e y := by
  obtain ⟨x,xy⟩ := step.1.onto y
  exact (step.2.2 _ _ xy).elim (fun xe => .inr (((ex_contact sym step ret).2 _ _ xy).mp xe)) Or.inl

/-- Disjoint silent projections would exclude every common neighbor
    of two distinct directions. The argument needs no choice of one. -/
theorem ex_intersect (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e) (nk : ¬ Origin Q k)
    (ind : ∀ t, Radial Q k t → ¬ Radial Q e t)
    (line : ∀ t, Radial Q k t → ∀ w, Radial Q k w → Aligned Q t w)
    (ze : Q z e) (kz : sx_quiet Q k z)
    (dis : ∀ y, sx_quiet Q e y → sx_quiet Q k y → False) : False := by
  obtain ⟨a,az⟩ := step.1.onto z
  have no (x : X) (xe : Q x e) (same : Same Q k x a) : False := by
    obtain ⟨y,xy⟩ := step.1.total x
    apply dis y (((ex_contact sym step ret).2 _ _ xy).mp xe)
    exact fun t rt h => kz t rt (((step.1.compare nk xy az).mp same t rt).mp h)
  have off : sx_quiet Q k a := by
    intro t rt at'
    apply ind t rt
    right
    rintro ⟨x,ex,tx⟩
    apply no x (sym _ _ ex)
    intro w rw
    obtain ⟨u,ru,row⟩ := line t rt w rw
    have useRow (p : X) : Q p u ↔ Q p w :=
      ⟨fun v => sym _ _ ((row p).mp (sym _ _ v)),fun v => sym _ _ ((row p).mpr (sym _ _ v))⟩
    exact (useRow x).symm.trans ((rb_shift_meet sym (sym _ _ tx) at' _ ru).trans (useRow a))
  exact no z ze fun t rt =>
    ⟨fun h => (kz t rt h).elim,fun h => (off t rt h).elim⟩

end

/-! ## ReturnExcCoverage -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b h k m x y z w t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}

/-- A regular orbit for every radial target contradicts the zero
    projection. Both contact cases use the same intersection argument. -/
theorem ex_no_cover (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e) (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) :
    ¬ ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a := by
  intro axes
  have ne := ex_live_e sym step
  have stop {k z : X} (off : ¬ Aligned Q e k) (ze : Q z e) (kz : sx_quiet Q k z) : False := by
    refine ex_intersect sym step ret (ex_live ne axes turn k) ?_ ?_ ze kz
      (fun _ a b => off (ex_two sym axes turn ne ret a b))
    · intro t kt et
      exact off (ex_transitive sym axes turn ⟨t,et,fun _ => Iff.rfl⟩
        (total_aligned_flip ⟨t,kt,fun _ => Iff.rfl⟩))
    intro t kt w kw
    exact ex_transitive sym axes turn (total_aligned_flip ⟨t,kt,fun _ => Iff.rfl⟩)
      ⟨w,kw,fun _ => Iff.rfl⟩
  rcases ex_decide sym step ret e with ⟨t,r,et⟩|q
  · obtain ⟨f,_,ef⟩ := sx_live ne ret
    have fe := ex_reverse sym axes turn ef
    have ft := ex_along sym axes turn (show Aligned Q e t from ⟨t,r,fun _ => Iff.rfl⟩) fe
    exact stop (fun a => (ex_along sym axes turn (total_aligned_flip a) ef) t r et)
      (sym _ _ et) ft
  obtain ⟨b,be⟩ := (ex_contact sym step ret).1
  exact stop (fun a => ex_along sym axes turn a q e (.inl rfl) be)
    be (ex_self sym axes turn q b)

/-- The point omitted by the orbit is forced onto the reference axis.
    It is fixed under every paired action, up to identical rows. -/
theorem ex_exception (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e)
    (loc : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a) (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) :
    e≠o ∧ (¬ ∃ z, Q e z ∧ Q o z) ∧ (¬ ∃ P R, sc_pair Q P R ∧ P e o) ∧
    rb_still Q o := by
  have no := ex_no_cover sym step ret turn
  have lost : ¬ ∃ P R, sc_pair Q P R ∧ P e o :=
    fun p => no fun _ r => (loc _ r).elim (fun eq => eq.symm ▸ p) id
  have neq : e≠o := fun eq => lost ⟨_,_,sc_refl Q,eq⟩
  have miss : ¬ ∃ z, Q e z ∧ Q o z := by
    intro t
    apply no
    intro a ra
    exact (loc _ ra).resolve_left fun eq =>
      (ra.resolve_left (fun h => neq (h.trans eq))) (eq.symm ▸ t)
  refine ⟨neq,miss,lost,?_⟩
  intro P R p z oz
  obtain ⟨a,ra,row⟩ := (p.1.2.2 oz e).mp ⟨o,.inr miss,fun _ => Iff.rfl⟩
  rcases loc a ra with eq|⟨_,_,m,ea⟩
  · exact eq ▸ row
  obtain ⟨_,n,go⟩ := ge_saturate m
  exact (lost ⟨_,_,sc_join n (rb_shift_back p),z,go _ _ _ ea row,oz⟩).elim

end

/-! ## ReturnExcMoving -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b k m x y z u t : X}
variable {M : X → X → Prop}

/-- If the reference moves, the only row fixed by every paired motion
    is the exception. An isolated loop there would force every neighbor
    of the reference to detect its entire row on a single projection. -/
theorem ex_moving (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e)
    (axis : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a)
    (fixed : rb_still Q o) (move : ¬ rb_still Q e) : Origin Q o := by
  obtain ⟨f,nf,q⟩ := sx_live (ex_live_e sym step) ret
  obtain ⟨m,oe,alt⟩ := step
  obtain ⟨b,bf⟩ := m.onto f
  have be := (alt _ _ bf).resolve_right fun ⟨a,ra,fa⟩ => q _ ra fa
  have alone (x : X) (ox : Q o x) : x=o := by
    have stop := rb_still_next sym fixed ox
    have rx : Radial Q e x := by
      right
      rintro ⟨k,ek,xk⟩
      exact move (rb_still_next sym (rb_still_next sym stop xk) (sym _ _ ek))
    rcases axis x rx with eq|⟨_,_,p,ex⟩
    · exact eq
    have row := stop _ _ (rb_shift_back p) e ex
    obtain rfl := rx.resolve_right fun miss =>
      miss ⟨b,sym _ _ be,(row b).mpr (sym _ _ be)⟩
    exact (move stop).elim
  intro t ot
  have oo : Q o o := alone t ot ▸ ot
  apply nf
  intro u fu
  have uf := sym _ _ fu
  apply q u _ fu
  right
  rintro ⟨k,ek,uk⟩
  have ko : Radial Q k o := by
    right
    rintro ⟨z,kz,oz⟩
    obtain rfl := alone z oz
    exact move (rb_still_next sym (rb_still_next sym fixed (sym _ _ kz)) (sym _ _ ek))
  obtain ⟨x,xu⟩ := m.onto u
  have same := (m.compare (fun z => z e (sym _ _ ek)) oe xu).mpr (rb_shift_meet sym ek uk)
  obtain rfl := alone x (sym _ _ ((same o ko).mp oo))
  exact q e (.inl rfl) (sym _ _ ((dc_parallel_row sym m oe xu (fun _ => Iff.rfl) f).mpr uf))

end

/-! ## ReturnMeetBase -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a h k x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {M : X → X → Prop}

theorem mt_ne (step : ex_shift Q e o M)
    (free : ¬ M e e) : e≠o :=
  fun eq => free (eq ▸ step.2.1)

theorem mt_decide (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (quiet : sx_quiet Q e f) (y : X) :
    (∃ t, Radial Q e t ∧ Q y t) ∨ sx_quiet Q e y := by
  obtain ⟨x,xy⟩ := step.1.onto y
  exact (step.2.2 _ _ xy).elim (fun xe => .inr (((ex_contact_of sym step quiet).2 _ _ xy).mp xe)) Or.inl

/-- Disjoint silent projections would exclude every common neighbor
    of two distinct directions. The argument needs no choice of one. -/
theorem mt_intersect (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (quiet : sx_quiet Q e f) (nk : ¬ Origin Q k)
    (ind : ∀ t, Radial Q k t → ¬ Radial Q e t)
    (line : ∀ t, Radial Q k t → ∀ w, Radial Q k w → Aligned Q t w)
    (ze : Q z e) (kz : sx_quiet Q k z)
    (dis : ∀ y, sx_quiet Q e y → sx_quiet Q k y → False) : False := by
  obtain ⟨a,az⟩ := step.1.onto z
  have no (x : X) (xe : Q x e) (same : Same Q k x a) : False := by
    obtain ⟨y,xy⟩ := step.1.total x
    apply dis y (((ex_contact_of sym step quiet).2 _ _ xy).mp xe)
    exact fun t rt h => kz t rt (((step.1.compare nk xy az).mp same t rt).mp h)
  have off : sx_quiet Q k a := by
    intro t rt at'
    apply ind t rt
    right
    rintro ⟨x,ex,tx⟩
    apply no x (sym _ _ ex)
    intro w rw
    obtain ⟨u,ru,row⟩ := line t rt w rw
    have useRow (p : X) : Q p u ↔ Q p w :=
      ⟨fun v => sym _ _ ((row p).mp (sym _ _ v)),fun v => sym _ _ ((row p).mpr (sym _ _ v))⟩
    exact (useRow x).symm.trans ((rb_shift_meet sym (sym _ _ tx) at' _ ru).trans (useRow a))
  exact no z ze fun t rt =>
    ⟨fun h => (kz t rt h).elim,fun h => (off t rt h).elim⟩

end

/-! ## ReturnMeetQuiet -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d h j k l x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

/-- With a common axis orbit, two incident directions that are quiet on
their own axes cannot have disjoint sets of quiet points. -/
theorem mt_share (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (step : ex_shift Q e o M) (self : sx_quiet Q e e) (ek : Q e k)
    (dis : ∀ x, sx_quiet Q e x → sx_quiet Q k x → False) : False := by
  refine mt_intersect sym step self (ex_live (ex_live_e sym step) axes turn k)
    ?_ ?_ (sym _ _ ek) (ex_self sym axes turn self k) dis
  · intro t kt et
    have h := ex_transitive sym axes turn
      (show Aligned Q e t from ⟨t,et,fun _ => Iff.rfl⟩)
      (total_aligned_flip (show Aligned Q k t from ⟨t,kt,fun _ => Iff.rfl⟩))
    exact ex_along sym axes turn h self e (.inl rfl) (sym _ _ ek)
  intro t kt w kw
  exact ex_transitive sym axes turn (total_aligned_flip ⟨t,kt,fun _ => Iff.rfl⟩)
    ⟨w,kw,fun _ => Iff.rfl⟩

/-- Transfer an isolated incidence in the quiet set of the reference
to every direction. The output is determined up to alignment. -/
theorem mt_partner (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (ek : Q e k) (pin : ∀ z, sx_quiet Q e z → Q z k → z=e) (x : X) :
    ∃ b, Q x b ∧ ∀ z, sx_quiet Q x z → Q z b → Aligned Q x z := by
  obtain ⟨a,_,d,xa,ea⟩ := turn x
  obtain ⟨_,_,p,v⟩ := ex_cover_axis axes ea
  obtain ⟨j,kj⟩ := p.2.1.1 k
  obtain ⟨b,bj⟩ := d.right j
  refine ⟨b,(d.edge xa bj).mpr ((p.2.2 v kj).mp ek),?_⟩
  intro z xz zb
  obtain ⟨c,zc⟩ := d.left z
  obtain ⟨u,uc⟩ := p.1.2.1 c
  have ca := ex_reverse sym axes turn (rr_quiet d xa zc xz)
  have ec := ex_reverse sym axes turn (ex_along sym axes turn (total_aligned_flip ea) ca)
  have eu : sx_quiet Q e u := by
    intro t rt ut
    obtain ⟨l,rl,cl⟩ := (rb_contact_move (e:=e) sym p uc).mp ⟨t,rt,ut⟩
    exact ec _ rl cl
  have eq := pin u eu ((p.2.2 uc kj).mpr ((d.edge zc bj).mp zb))
  subst u
  exact four_aligned d.flip xa zc (ex_transitive sym axes turn (total_aligned_flip ea) (p.1.aligned uc))

/-- Extend the column test to its direction by changing both legs of
a paired motion. -/
theorem mt_pin_axis (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (pin : ∀ z, sx_quiet Q x z → Q z b → Aligned Q x z)
    (xz : sx_quiet Q x z) (bt : Radial Q b t) (zt : Q z t) : Aligned Q x z := by
  obtain ⟨_,_,p,v⟩ := ex_orbit sym axes turn
    (show Aligned Q b t from ⟨t,bt,fun _ => Iff.rfl⟩)
  obtain ⟨u,uz⟩ := p.2.1.2.1 z
  have xu := ex_along sym axes turn (total_aligned_flip (p.2.1.aligned uz)) xz
  have al := pin u xu (((sc_swap sym p).2.2 uz v).mpr zt)
  exact ex_transitive sym axes turn al (p.2.1.aligned uz)

end

/-! ## ReturnMeetTransport -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c h i k m x y z u t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

/-- One point remaining quiet in a direction forces its whole quiet
class to be preserved in both directions by the parallel motion. -/
theorem mt_keep (m : Generation.Parallel Q M) (nk : ¬ Origin Q k)
    (ab : M a b) (xy : M x y) (ka : sx_quiet Q k a) (kb : sx_quiet Q k b) :
    sx_quiet Q k x ↔ sx_quiet Q k y := by
  constructor
  · intro kx t rt yt
    have h : Same Q k x a := fun s rs =>
      ⟨fun h => (kx s rs h).elim,fun h => (ka s rs h).elim⟩
    exact kb _ rt (((m.compare nk xy ab).mp h t rt).mp yt)
  intro ky t rt xt
  have h : Same Q k y b := fun s rs =>
    ⟨fun h => (ky s rs h).elim,fun h => (kb s rs h).elim⟩
  exact ka _ rt (((m.compare nk xy ab).mpr h t rt).mp xt)

/-- If the displaced column hit its old direction it would align with
the reference. A common quiet direction and its isolated column would
then retain both readings, contradicting the contact rule. -/
theorem mt_transport (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (step : ex_shift Q e o M) (self : sx_quiet Q e e) (ek : Q e k)
    (pin : ∀ z, sx_quiet Q e z → Q z k → z=e) (ky : M k y) : sx_quiet Q k y := by
  intro t rt yt
  have c := (ex_contact_of sym step self).2
  have ey := mt_pin_axis sym axes turn (x:=e) (b:=k)
    (fun z ez zk => ⟨z,.inl (pin _ ez zk).symm,fun _ => Iff.rfl⟩)
    ((c _ _ ky).mp (sym _ _ ek)) rt yt
  apply mt_share sym axes turn step self ek
  intro x ex kx
  obtain ⟨b,xb,bpin⟩ := mt_partner sym axes turn ek pin x
  have xe := ex_reverse sym axes turn ex
  have xk := ex_reverse sym axes turn kx
  have be : sx_quiet Q b e := by
    intro a ra ea
    have u := mt_pin_axis sym axes turn bpin xe ra ea
    exact ex_along sym axes turn u kx k (.inl rfl) ek
  have bk : sx_quiet Q b k := by
    intro a ra ka
    have u := mt_pin_axis sym axes turn bpin xk ra ka
    exact ex_along sym axes turn u ex e (.inl rfl) (sym _ _ ek)
  have live := ex_live (ex_live_e sym step) axes turn
  obtain ⟨z,xz⟩ := step.1.total x
  have q := (mt_keep step.1 (live x) ky xz xk (ex_along sym axes turn ey xe)).mp
    (ex_self sym axes turn self x)
  have bz : sx_quiet Q b z := by
    intro i ri zi
    have u := mt_pin_axis sym axes turn bpin q ri zi
    exact ex e (.inl rfl) ((c x z xz).mpr (ex_along sym axes turn u ex))
  exact (mt_keep step.1 (live b) ky xz bk (ex_along sym axes turn ey be)).mpr bz b (.inl rfl) xb

end

/-! ## ReturnLocalWeak -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a d h k m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

theorem lc_common (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turn : ∀ x, ¬¬ ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (quiet : sx_quiet Q e f)
    (off : ¬ Aligned Q e k) (ze : Q z e) (kz : sx_quiet Q k z)
    (dis : ∀ y, sx_quiet Q e y → sx_quiet Q k y → False) : False := by
  apply turn k
  intro h
  have nk : ¬ Origin Q k := by
    obtain ⟨_,_,d,ka,ea⟩ := h
    obtain ⟨_,_,m,u⟩ := ex_cover_axis axes ea
    exact fun t => ex_live_e sym step ((sc_origin m u).mpr ((d.origin ka).mp t))
  refine mt_intersect sym step quiet nk ?_ ?_ ze kz dis
  · intro t kt et
    obtain ⟨_,_,p,v⟩ := axes _ et
    exact off (total_aligned_flip ((p.1.2.2 v k).mpr ⟨t,kt,fun _ => Iff.rfl⟩))
  intro t kt w kw
  obtain ⟨_,_,p,v⟩ := lc_orbit axes h (show Aligned Q k t from ⟨t,kt,fun _ => Iff.rfl⟩)
  exact total_aligned_flip ((p.1.2.2 v w).mp
    (total_aligned_flip ⟨w,kw,fun _ => Iff.rfl⟩))

end

/-! ## ReturnContactQuiet -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h x y z w v t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J P : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

/-- Two rows silent in both directions coincide, even before finding an empty row.
Pull both rows back onto the contact set of e. -/
theorem cpx_quiet (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (q : sx_quiet Q e f) (nf : ¬ Origin Q f)
    (proj : ∀ x y, Q x e → Q y e → Same Q f x y → SameRow Q x y)
    (ex : sx_quiet Q e x) (fx : sx_quiet Q f x)
    (ey : sx_quiet Q e y) (fy : sx_quiet Q f y) : SameRow Q x y := by
  obtain ⟨a,ax⟩ := step.1.onto x
  obtain ⟨b,by'⟩ := step.1.onto y
  have contact := (ex_contact_of sym step q).2
  apply dc_parallel_row sym step.1 ax by'
  apply proj _ _ ((contact _ _ ax).mpr ex) ((contact _ _ by').mpr ey)
  apply (step.1.compare nf ax by').mpr
  exact fun t rt => ⟨fun h => (fx _ rt h).elim,fun h => (fy _ rt h).elim⟩

/-- A full radial orbit would force the reference to be stationary. -/
theorem cpx_fixed (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f) (nf : ¬ Origin Q f)
    (proj : ∀ x y, Q x e → Q y e → Same Q f x y → SameRow Q x y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a) : ¬¬ rb_still Q e := by
  have turn := lc_weak sym axes loc
  have back := lc_reverse sym axes turn q
  have pt : ¬¬ ∃ y, sx_quiet Q e y ∧ sx_quiet Q f y := by
    intro bad
    obtain ⟨a,r,ea⟩ := (mt_decide sym step q e).resolve_right (fun s => bad ⟨e,s,back⟩)
    have off : ¬ Aligned Q e f := fun al =>
      lc_along sym axes turn (total_aligned_flip al) q a r ea
    have fa := lc_along sym axes turn (show Aligned Q e a from ⟨a,r,fun _ => Iff.rfl⟩) back
    exact lc_common sym step turn axes q off (sym _ _ ea) fa
      (fun y ey fy => bad ⟨y,ey,fy⟩)
  intro bad
  apply pt
  rintro ⟨y,ey,fy⟩
  have fixed : rb_still Q y := fun _ _ p _ yz =>
    cpx_quiet sym step q nf proj ey fy (oc_quiet sym p yz ey) (oc_quiet sym p yz fy)
  have lift (a : X) (D : X → X → Prop) (d : Bridge Q Q D) (ya : D y a)
      (ea : Aligned Q e a) : rb_still Q e := by
    have fixedA : rb_still Q a := by
      intro H J p z az
      obtain ⟨w,wz⟩ := d.right z
      exact (ir_push_row d ya wz).mp
        (fixed _ _ (ir_pair d.flip p) w ⟨a,z,ya,wz,az⟩)
    obtain ⟨_,_,p,v⟩ := ex_cover_axis axes ea
    intro H J h z ez t
    exact (fixedA _ _ (rb_shift_back p) _ v t).symm.trans
      (fixedA _ _ (sc_join (rb_shift_back p) h) _ ⟨e,v,ez⟩ t)
  apply turn y
  rintro ⟨a,D,d,ya,ea⟩
  exact bad (lift a D d ya ea)

end

/-! ## ReturnContactOmission -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i x y z u v t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P T : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

/-- Either self-reading of e rules out full radial coverage. -/
theorem cpx_partial (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (proj : ∀ x y, Q x e → Q y e → Same Q f x y → SameRow Q x y) :
    ¬ ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a := by
  intro axes
  have ne := ex_live_e sym step
  have nf : ¬ Origin Q f := fun h => ne ((d.origin fe).mp h)
  have back := lc_reverse sym axes (lc_weak sym axes loc) q
  apply cpx_fixed sym step loc q nf proj axes
  intro fixed
  have line (z : X) (rz : Radial Q e z) : z=e := by
    obtain ⟨_,_,p,ez⟩ := axes _ rz
    exact (rz.resolve_right (fun h => ne fun t et =>
      h ⟨t,et,(fixed _ _ p _ ez t).mp et⟩)).symm
  have row (z : X) (al : Aligned Q e z) : SameRow Q e z := by
    obtain ⟨b,rb,r⟩ := al
    exact line _ rb ▸ r
  have ee : Q e e := by
    rcases mt_decide sym step q e with ⟨t,r,et⟩|silent
    · exact line _ r ▸ et
    have ff := rr_quiet d.flip fe fe silent
    have ef := cpx_quiet sym step q nf proj silent back q ff
    have lift {i} (ie : Q i e) : Q i f := sym _ _ ((ef i).mp (sym _ _ ie))
    obtain ⟨p,pe⟩ := (ex_contact_of sym step q).1
    have rp : Radial Q e p := by
      right
      rintro ⟨z,ez,pz⟩
      have ze := sym _ _ ez
      have prows := proj p z pe ze (rb_shift_meet sym (lift pe) (lift ze))
      have pp := (prows p).mpr (sym _ _ pz)
      obtain ⟨a,T,v,pa,ea⟩ := loc p pe
      have r := row _ ea
      exact silent _ (.inl rfl) ((r e).mpr (sym _ _ ((r a).mpr ((v.edge pa pa).mp pp))))
    exact (silent _ (.inl rfl) (line _ rp ▸ pe)).elim
  have ff := (d.edge fe fe).mpr ee
  have apart : ¬ Q e f := back f (.inl rfl)
  apply (show ¬¬ ∃ x, Q x e ∧ Q x f from by
    intro bad
    have h : Radial Q e f := .inr (fun ⟨z,ez,fz⟩ => bad ⟨z,sym _ _ ez,sym _ _ fz⟩)
    exact apart ((line f h).symm ▸ ee))
  rintro ⟨x,xe,hit⟩
  have decide (z : X) : Q z f ∨ sx_quiet Q f z := by
    obtain ⟨a,za⟩ := d.left z
    rcases mt_decide sym step q a with ⟨t,r,at'⟩|silent
    · exact .inl ((d.edge za fe).mpr (line _ r ▸ at'))
    exact .inr (rr_quiet d.flip fe za silent)
  obtain ⟨a,T,v,xa,ea⟩ := loc x xe
  obtain ⟨b,eb⟩ := v.left e
  obtain ⟨c,fc⟩ := v.left f
  have r := row _ ea
  have be := sym _ _ ((r b).mpr ((v.edge xa eb).mp xe))
  have ce := sym _ _ ((r c).mpr ((v.edge xa fc).mp hit))
  have split {i} (ie : Q i e) : SameRow Q e i ∨ Q i f := by
    rcases decide i with h|h
    · exact .inr h
    exact .inl (proj _ _ ee ie (fun t rt =>
      ⟨fun u => (back _ rt u).elim,fun u => (h _ rt u).elim⟩))
  have bc : ¬ Q b c := fun h => apart ((v.edge eb fc).mpr h)
  have bf := (split be).resolve_left (fun p => bc ((p c).mp (sym _ _ ce)))
  have cf := (split ce).resolve_left (fun p => bc (sym _ _ ((p b).mp (sym _ _ be))))
  have sameBC := proj b c be ce (rb_shift_meet sym bf cf)
  exact bc ((sameBC c).mpr ((v.edge fc fc).mp ff))

end

/-! ## IntrinsicRowsRepeat -/
section
variable {X : Type} {Q : X → X → Prop}
variable {d h x y z : X}
variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {A B : Y}

theorem ir_next {S : X → Prop} {T : Y → Prop} (d : Bridge Q R G)
    (h : ∀ x y, G x y → (S x ↔ T y)) (dx : G x A) (step : sx_next Q S x) :
    sx_next R T A := by
  obtain ⟨y,ny,sy,yx⟩ := step
  obtain ⟨B,dy⟩ := d.left y
  exact ⟨B,fun z => ny ((d.origin dy).mpr z),(h _ _ dy).mp sy,ir_quiet d dy dx yx⟩

end

/-! ## ReturnExtFirst -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e a b d h x y t : X}
variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {E : Y}

/-- Induct on the given layer. Its return transfers without a
    specified period or a simultaneous iterate of the motions. -/
theorem ex_return_map (d : Bridge Q R G) (de : G e E) (r : sx_return Q e) :
    sx_return R E := by
  obtain ⟨S,run,hit,align⟩ := r
  have lift : ∃ T, sx_layer R E T ∧ ∀ x y, G x y → (S x ↔ T y) := by
    apply run (fun U => ∃ T, sx_layer R E T ∧ ∀ x y, G x y → (U x ↔ T y))
    · exact ⟨sx_quiet R E,fun _ base _ => base,
        fun _ _ h => ⟨ir_quiet d de h,ir_quiet d.flip de h⟩⟩
    rintro U ⟨T,t,match'⟩
    refine ⟨sx_next R T,fun P base step => step _ (t P base step),?_⟩
    intro x y xy
    exact ⟨ir_next d match' xy,ir_next d.flip (fun a b ba => (match' b a ba).symm) xy⟩
  obtain ⟨T,t,match'⟩ := lift
  refine ⟨T,t,(match' _ _ de).mp hit,?_⟩
  intro y ty
  obtain ⟨x,dx⟩ := d.right y
  exact (ir_aligned d de dx).mp (align x ((match' _ _ dx).mpr ty))

end

/-! ## SymmetryCoreRun -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e h m : X}
variable {M N : X → X → Prop}
variable {S : X → Prop} {W : (X → X → Prop) → (X → X → Prop)}

/-- One iteration advances all reachable directions and all
    candidate motions together. The common positive length is
    expressed by closure. There is no time or scalar parameter. -/
def sc_run (Q : (X → X → Prop)) (e : X) (S : X → Prop) (W : (X → X → Prop) → (X → X → Prop)) :=
  ∀ P : (X → Prop) → ((X → X → Prop) → (X → X → Prop)) → Prop, P (sx_quiet Q e) (fun M => M) →
    (∀ A B, P A B → P (sx_next Q A) (fun M => Chain (B M) M)) → P S W

theorem sc_layer (run : sc_run Q e S W) : sx_layer Q e S :=
  fun P first step => run (fun A _ => P A) first (fun A _ => step A)

theorem sc_pair_run (run : sc_run Q e S W) (m : sc_pair Q M N) :
    sc_pair Q (W M) (W N) :=
  run (fun _ B => sc_pair Q (B M) (B N)) m fun _ _ h => sc_join h m

end

/-! ## SymmetryCoreRecover -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e : X}
variable {M : X → X → Prop}

theorem sc_twice (Q : X → X → Prop) (e : X) :
    sc_run Q e (sx_next Q (sx_quiet Q e)) (fun M => Chain M M) :=
  fun _ first step => step _ _ first

end

/-! ## SymmetryCoreSeparate -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e : X}
variable {M : X → X → Prop}

theorem sc_first (Q : X → X → Prop) (e : X) :
    sc_run Q e (sx_quiet Q e) (fun M => M) := fun _ first _ => first

end

/-! ## ReturnBasisWalk -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e a b h x y z w u v t : X}
variable {M : X → X → Prop}
variable {S : X → Prop}

/-- Follow just two points by the same motion. The perpendicular layer
    advances at each step. Closure expresses a positive number of steps. -/
def rb_walk (Q : X → X → Prop) (e b : X) (M : X → X → Prop)
    (S : X → Prop) (a z : X) :=
  ∀ P : (X → Prop) → X → X → Prop,
    (∀ x y, M e x → M b y → P (sx_quiet Q e) x y) →
    (∀ A x y u v, P A x y → M x u → M y v → P (sx_next Q A) u v) → P S a z

theorem rb_trace (w : rb_walk Q e b M S a z) :
    ∃ W, sc_run Q e S W ∧ W M e a ∧ W M b z := by
  apply w (fun A x y => ∃ W, sc_run Q e A W ∧ W M e x ∧ W M b y)
  · intro x y ex by'
    exact ⟨_,sc_first Q e,ex,by'⟩
  rintro A x y u v ⟨W,r,p,q⟩ xu yv
  exact ⟨fun T => Chain (W T) T,fun _ start step => step _ _ (r _ start step),
    ⟨x,p,xu⟩,y,q,yv⟩

theorem rb_layer_row (h : sx_layer Q e S) (row : SameRow Q x y) (sx : S x) : S y := by
  have prop := h (fun A => A x → A y)
    (fun q t rt yt => q _ rt ((row t).mpr yt)) (by
      rintro A _ ⟨v,nv,av,q⟩
      exact ⟨v,nv,av,fun t rt yt => q _ rt ((row t).mpr yt)⟩)
  exact prop sx

end

/-! ## ReturnGeoWalk -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e a b k x y z w u v : X}
variable {M N : X → X → Prop}

/-- Advance one point while the quiet layer advances. -/
def ge_walk (Q : X → X → Prop) (e : X) (M : X → X → Prop) (S : X → Prop) (a : X) :=
  ∀ P : (X → Prop) → X → Prop,
    (∀ x, M e x → P (sx_quiet Q e) x) →
    (∀ A x y, P A x → M x y → P (sx_next Q A) y) → P S a

variable {S : X → Prop}

theorem ge_follow (p : sc_pair Q M N) (w : ge_walk Q e M S a) (b : X) :
    ∃ z, rb_walk Q e b M S a z := by
  apply w (fun A x => ∃ y, rb_walk Q e b M A x y)
  · intro x ex
    obtain ⟨z,bz⟩ := p.1.1 b
    exact ⟨z,fun _ start _ => start x z ex bz⟩
  rintro A x u ⟨y,k⟩ xu
  obtain ⟨v,yv⟩ := p.1.1 y
  exact ⟨v,fun P start step => step _ _ _ _ _ (k P start step) xu yv⟩

end

/-! ## ReturnPolarityMove -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e a d h k x y z w u v t : X}
variable {M : X → X → Prop}
variable {P R U V A B T : X → X → Prop}

theorem po_move_pair (d : Equivalent Q R) (h : sc_pair Q U V) : sc_pair R U V := by
  have line {H : X → X → Prop} (v : LineMotion Q H) : LineMotion R H :=
    ⟨v.1,v.2.1,fun xy k => (aligned_change d k _).symm.trans
      ((v.2.2 xy k).trans (aligned_change d k _))⟩
  exact ⟨line h.1,line h.2.1,fun xu yv => (d _ _).symm.trans ((h.2.2 xu yv).trans (d _ _))⟩

/-- A walk uses the same arrows and endpoints. At each stage it
    produces an equivalent layer, without equating predicates. -/
theorem po_move_walk (d : Equivalent Q R) {S : X → Prop} (w : ge_walk Q e M S a) :
    ∃ T, ge_walk R e M T a ∧ ∀ z, S z ↔ T z := by
  apply w (fun A x => ∃ B, ge_walk R e M B x ∧ ∀ z, A z ↔ B z)
  · intro x ex
    exact ⟨_,fun _ init _ => init x ex,fun _ => po_move_quiet d⟩
  rintro A x y ⟨B,u,eq⟩ xy
  refine ⟨sx_next R B,fun P init step => step _ _ _ (u P init step) xy,?_⟩
  intro z
  exact exists_congr fun t => and_congr (not_congr (d.origin t))
    (and_congr (eq t) (po_move_quiet d))

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-! ## NativeDirectionPanel -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
variable {X : Type} {Q : X → X → Prop} {x y : X}

def Thin (Q : X → X → Prop) := ∀ {x y}, SameRow Q x y → ¬ x≠y

end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile

/-! ## NativeFrameDilation -/
section
open NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q T : X → X → Prop} {e x y z k : X}

structure Dilation (Q T : X → X → Prop) : Prop where
  total : ∀ x, ∃ y, T x y
  ray : ∀ {x y}, T x y → Radial Q x y
  compatible : ∀ {k x y u v}, ¬ Origin Q k → Same Q k x y → T x u → T y v → Same Q k u v

def ProjectiveTimes (Q : X → X → Prop) (e x y z : X) :=
  Radial Q e x ∧ Radial Q e y ∧ Radial Q e z ∧
  ∃ T, Dilation Q T ∧ T e x ∧ T y z

end

/-! ## NativeFrameProjective -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e x y z : X}

def ProjectivePlus (Q : X → X → Prop) (e x y z : X) :=
  Radial Q e x ∧ Radial Q e y ∧ Radial Q e z ∧ IntrinsicSum Q x y z

end

/-! ## NativeFrameProjectivePair -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q T : X → X → Prop} {e x y z v : X}

def ProjectiveScale (Q : X → X → Prop) (e x y z : X) :=
  Radial Q e x ∧ ∃ T w, Dilation Q T ∧ T e x ∧ T y w ∧ SameRow Q w z

def ProjectivePairing (Q : X → X → Prop) (e x y z : X) :=
  Radial Q e z ∧ ∀ s v, ProjectiveScale Q e s y v → (Q z s ↔ Q x v)

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile

/-! ## NativeFrameCalculus -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
variable {X : Type}

namespace Projective

abbrev plus := @ProjectivePlus X

abbrev times := @ProjectiveTimes X

abbrev pairing := @ProjectivePairing X

end Projective

end Concise.NativeIncidenceDiagram.LocalBook.Profile

/-! ## NativeFrameTable -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
variable {X : Type}
variable {x y z c u v : X}
variable {K : X → X → X → Prop} {S : X → X → Prop}

theorem KeepsLabels.edges (c : KeepsLabels K S) (sx : S x u) (sy : S y v) :
    KernelEdges K x y ↔ KernelEdges K u v :=
  exists_congr fun z => exists_congr fun _ => and_congr (c sx sy z) Iff.rfl

end Concise.NativeIncidenceDiagram.LocalBook.Profile

/-! ## NativeFrameTranslate -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {x y z : X} {u v w : Y}

namespace Bridge
variable (d : Bridge Q R G)
include d

private theorem send_sum (gx : G x u) (gy : G y v) (gz : G z w) (s : IntrinsicSum Q x y z) :
    IntrinsicSum R u v w := by
  obtain ⟨T,t,az⟩ := s
  let V := fun p q r => ∃ l m n, G l p ∧ G m q ∧ G n r ∧ T l m n
  refine ⟨V,⟨?_,?_,?_⟩,x,y,z,gx,gy,gz,az⟩
  · intro p q
    obtain ⟨l,gl⟩ := d.right p
    obtain ⟨m,gm⟩ := d.right q
    obtain ⟨n,h⟩ := t.total l m
    obtain ⟨r,gn⟩ := d.left n
    exact ⟨r,l,m,n,gl,gm,gn,h⟩
  · intro o ho p
    obtain ⟨j,gj⟩ := d.right o
    obtain ⟨l,gl⟩ := d.right p
    obtain ⟨left,right⟩ := t.zero ((d.origin gj).mpr ho) l
    exact ⟨⟨j,l,l,gj,gl,gl,left⟩,⟨l,j,l,gl,gj,gl,right⟩⟩
  · intro k _ _ _ _ _ _ nk first second h g
    obtain ⟨j,gj⟩ := d.right k
    obtain ⟨_,_,_,gl,gm,gn,hl⟩ := h
    obtain ⟨_,_,_,gp,gq,gr,hp⟩ := g
    exact d.same gj gn gr (t.compatible (fun oj => nk ((d.origin gj).mp oj))
      (d.flip.same gj gl gp first) (d.flip.same gj gm gq second) hl hp)

theorem intrinsic (gx : G x u) (gy : G y v) (gz : G z w) :
    IntrinsicSum Q x y z ↔ IntrinsicSum R u v w :=
  ⟨d.send_sum gx gy gz,d.flip.send_sum gx gy gz⟩

end Bridge

end Concise.NativeIncidenceDiagram.LocalBook.Profile

import NativeFrameTranslate

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open Seed

/-! ## NativeDirectionIncidence -/
section
open NativeIncidencePlane (Origin Radial)
open NativeIncidencePlane (Same)
variable {X : Type} {Q P : X → X → Prop}
variable {e g k x y z b r u v : X}
variable {S : X → X → Prop}

def Normalized (Q : X → X → Prop) (u : X) :=
  ∃ z v, Origin Q z ∧ IntrinsicSum Q v u z ∧ Q v u

def HasUnit (Q : X → X → Prop) (x : X) :=
  ∃ u, Radial Q u x ∧ Normalized Q u

def ReachesLine (Q : X → X → Prop) (e x : X) :=
  ∃ S y, Bridge Q Q S ∧ S x y ∧ Radial Q e y

def Sweep (Q : X → X → Prop) (e : X) :=
  ∀ x, Same Q e e x → ReachesLine Q e x

def Transitive (Q : X → X → Prop) (e : X) := ∀ x, ReachesLine Q e x

theorem swap_radial (r : Radial Q x y) : Radial Q y x :=
  r.elim (fun eq => .inl eq.symm) (fun n => .inr fun ⟨z,h,k⟩ => n ⟨z,k,h⟩)

theorem normalized_transport (b : Bridge Q P S) (sx : S x y)
    (n : Normalized Q x) : Normalized P y := by
  obtain ⟨z,v,hz,g,h⟩ := n
  obtain ⟨_,sv⟩ := b.left v
  obtain ⟨_,sz⟩ := b.left z
  exact ⟨_,_,(b.origin sz).mp hz,(b.intrinsic sv sx sz).mp g,(b.edge sv sx).mp h⟩

theorem pull_unit (one : Normalized Q e) (reach : ReachesLine Q e x) :
    HasUnit Q x := by
  obtain ⟨_,_,b,sx,ry⟩ := reach
  obtain ⟨u,su,_,ru⟩ := b.flip.ray sx (swap_radial ry)
  exact ⟨u,swap_radial ru,normalized_transport b.flip su one⟩

end

/-! ## NativeDirectionPlane -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e g x y z r s : X}

def Homogeneous (Q : X → X → Prop) (e : X) :=
  ∀ x, ∃ S y, Bridge Q Q S ∧ S x y ∧ Radial Q e y ∧ ∀ z, S z y → ¬ x≠z

theorem Homogeneous.transitive (h : Homogeneous Q e) : Transitive Q e := by
  intro x
  obtain ⟨S,y,g,s,r,_⟩ := h x
  exact ⟨S,y,g,s,r⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction

/-! ## ClaudeStart -/
namespace Concise.ClaudeModel
open Fld
open Concise.NativeIncidencePlane (Origin Same)
open Concise.NativeIncidenceDiagram.LocalBook (SameRow)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation (Parallel Slide)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction (Homogeneous)
variable {F : Type} [Fld F]

def ad (x y : Pt F) : Pt F := (x.1 + y.1, x.2 + y.2)

theorem sub_eq {a b : F} (p : a + -b = 𝟘) : a = b := by
  have k : a = a + -b + b := by fring
  rw [k, p, zero_add]

theorem add_right_cancel {a b c : F} (p : a + c = b + c) : a = b := by
  rw [addC a c, addC b c] at p
  exact add_cancel p

theorem one_ne_neg_one : (𝟙 : F) ≠ -𝟙 := fun p => by
  have k : (𝟙 : F) * 𝟙† + 𝟙 * 𝟙† = 𝟙 + -𝟙 := by
    have a : (𝟙 : F) * 𝟙† + 𝟙 * 𝟙† = 𝟙 + 𝟙 := by fring
    rw [a]
    exact congrArg (fun t : F => 𝟙 + t) p
  rw [addN] at k
  exact Fld.one_ne_zero (Fld.aniso 𝟙 𝟙 k).1

theorem origin_iff' {x : Pt F} : Origin Q x ↔ x = po := origin_iff

theorem not_origin {x : Pt F} : ¬Origin Q x ↔ x ≠ po :=
  ⟨fun n p => n (origin_iff'.mpr p), fun n p => n (origin_iff'.mp p)⟩

theorem same_iff' {k x y : Pt F} (hk : k ≠ po) : Same Q k x y ↔ h x k = h y k := same_iff hk

theorem Q_symm {a x : Pt F} (p : Q a x) : Q x a := by
  have k : h x a = (h a x)† := by fring [h]
  have p' : h a x = -𝟙 := p
  show h x a = -𝟙
  rw [k, p', cjN, cj1]

theorem h_ad_left (x y k : Pt F) : h (ad x y) k = h x k + h y k := by fring [h, ad]

theorem h_perp (x : Pt F) : h x (perp x) = 𝟘 := by fring [h, perp]

theorem h_perp_det (x u : Pt F) : h u (perp x) = det x u := by fring [h, perp, det]

theorem perp_ne {x : Pt F} (hx : x ≠ po) : perp x ≠ po := fun p => by
  have a : -(x.2†) = 𝟘 := congrArg Prod.fst p
  have b : x.1† = 𝟘 := congrArg Prod.snd p
  have a' : x.2† = 𝟘 := neg_inj (a.trans neg_zero.symm)
  have c : x.1 = 𝟘 := by rw [← cjJ x.1, b, cj0]
  have d : x.2 = 𝟘 := by rw [← cjJ x.2, a', cj0]
  exact hx (pair_eq c d)

/-- A point is determined by its polar partners. -/
theorem row_inj {x y : Pt F} (r : SameRow Q y x) : y = x := by
  rcases decP x po with p | p
  · rw [p]
    exact origin_iff'.mp fun z q => not_Q_po z (by rw [← p]; exact (r z).mp q)
  · obtain ⟨z, hz⟩ := nbr p
    have hz' : h x z = -𝟙 := hz
    have q1 : h y z = -𝟙 := (r z).mpr hz
    have q2 : h y (ad z (perp x)) = -𝟙 := (r _).mpr (by
      show h x (ad z (perp x)) = -𝟙
      have a : h x (ad z (perp x)) = h x z + h x (perp x) := by fring [h, ad]
      rw [a, h_perp, add0, hz'])
    have a : h y (ad z (perp x)) = h y z + h y (perp x) := by fring [h, ad]
    rw [a, q1, h_perp_det] at q2
    have d0 : det x y = 𝟘 := add_cancel (q2.trans (add0 _).symm)
    obtain ⟨c, hc⟩ := dep p d0
    rw [hc, h_sm_left, hz'] at q1
    have k : c * -𝟙 = -c := by fring
    have c1 : c = 𝟙 := neg_inj (k.symm.trans q1)
    rw [hc, c1]
    exact pair_eq (one_mul _) (one_mul _)

theorem parallel_of {M : Pt F → Pt F → Prop} (tot : ∀ x, ∃ y, M x y) (onto : ∀ y, ∃ x, M x y)
    (cmp : ∀ {k x y u v : Pt F}, M x u → M y v → (h x k = h y k ↔ h u k = h v k)) :
    Parallel Q M :=
  ⟨tot, onto, fun nk a b =>
    ((same_iff' (not_origin.mp nk)).trans (cmp a b)).trans (same_iff' (not_origin.mp nk)).symm⟩

theorem par_h {M : Pt F → Pt F → Prop} (P : Parallel Q M) {k x y u v : Pt F} (hk : k ≠ po)
    (a : M x u) (b : M y v) : h x k = h y k ↔ h u k = h v k :=
  ((same_iff' hk).symm.trans (P.compare (not_origin.mpr hk) a b)).trans (same_iff' hk)

theorem par_fun {M : Pt F → Pt F → Prop} (P : Parallel Q M) {x u v : Pt F}
    (a : M x u) (b : M x v) : u = v := by
  have p := (par_h P pe_ne a b).mp rfl
  have q := (par_h P pf_ne a b).mp rfl
  rw [h_pe, h_pe] at p
  rw [h_pf, h_pf] at q
  exact pair_eq p q

theorem scale_parallel {c : F} (hc : c ≠ 𝟘) : Parallel Q (fun x y : Pt F => y = sm c x) := by
  obtain ⟨j, hj⟩ : ∃ j, c * j = 𝟙 := ⟨_, mulI hc⟩
  refine parallel_of (fun x => ⟨_, rfl⟩) (fun y => ⟨sm j y, pair_eq ?_ ?_⟩) ?_
  · have a : c * (j * y.1) = c * j * y.1 := by fring
    exact (a.trans (by rw [hj, one_mul])).symm
  · have a : c * (j * y.2) = c * j * y.2 := by fring
    exact (a.trans (by rw [hj, one_mul])).symm
  · intro k x y u v a b
    rw [a, b, h_sm_left, h_sm_left]
    exact ⟨fun p => by rw [p], fun p => mul_cancel hc p⟩

theorem par_det {M : Pt F → Pt F → Prop} (P : Parallel Q M) (m0 : M po po) {x u : Pt F}
    (m : M x u) : det x u = 𝟘 := by
  rcases decP x po with p | p
  · rw [p]; fring [det, po]
  · have a : h x (perp x) = h po (perp x) := by rw [h_perp, h_po]
    have b := (par_h P (perp_ne p) m m0).mp a
    rw [h_perp_det, h_po] at b
    exact b

theorem par_const {M : Pt F → Pt F → Prop} (P : Parallel Q M) {x y u v : Pt F} {c d : F}
    (m1 : M x u) (m2 : M y v) (e1 : u = sm c x) (e2 : v = sm d y) (hd : det x y ≠ 𝟘) : c = d := by
  have dn : ((x.1 + -y.1, x.2 + -y.2) : Pt F) ≠ po := fun p => by
    have a : x.1 = y.1 := sub_eq (congrArg Prod.fst p)
    have b : x.2 = y.2 := sub_eq (congrArg Prod.snd p)
    apply hd
    show x.1 * y.2 + -(x.2 * y.1) = 𝟘
    rw [a, b]; fring
  have a : h x (perp (x.1 + -y.1, x.2 + -y.2)) = h y (perp (x.1 + -y.1, x.2 + -y.2)) := by
    fring [h, perp]
  have b := (par_h P (perp_ne dn) m1 m2).mp a
  rw [e1, e2, h_sm_left, h_sm_left, ← a] at b
  have k : h x (perp (x.1 + -y.1, x.2 + -y.2)) = det x y := by fring [h, perp, det]
  rw [k, mulC c, mulC d] at b
  exact mul_cancel hd b

/-- A parallel relation fixing the origin is a dilation. -/
theorem par_scal {M : Pt F → Pt F → Prop} (P : Parallel Q M) (m0 : M po po) :
    ∃ c, ∀ x u, M x u → u = sm c x := by
  obtain ⟨ue, he⟩ := P.total pe
  obtain ⟨c, hc⟩ := dep pe_ne (par_det P m0 he)
  obtain ⟨uf, hf⟩ := P.total pf
  obtain ⟨c', hc'⟩ := dep pf_ne (par_det P m0 hf)
  have ef : det (pe : Pt F) pf ≠ 𝟘 := by
    have a : det (pe : Pt F) pf = 𝟙 := by fring [det, pe, pf]
    rw [a]; exact Fld.one_ne_zero
  have cc : c = c' := par_const P he hf hc hc' ef
  refine ⟨c, fun x u m => ?_⟩
  rcases decP x po with p | p
  · rw [p] at m ⊢
    rw [par_fun P m m0]
    exact pair_eq (mul_zero c).symm (mul_zero c).symm
  · obtain ⟨d, hd⟩ := dep p (par_det P m0 m)
    rcases Fld.dec (det pe x) 𝟘 with q | q
    · have x2 : x.2 = 𝟘 := by
        have a : det pe x = x.2 := by fring [det, pe]
        exact a.symm.trans q
      have x1 : x.1 ≠ 𝟘 := fun a => p (pair_eq a x2)
      have fx : det pf x ≠ 𝟘 := by
        have a : det pf x = -x.1 := by fring [det, pf]
        rw [a]
        exact fun b => x1 (neg_inj (b.trans neg_zero.symm))
      rw [hd, ← par_const P hf m hc' hd fx, cc]
    · rw [hd, ← par_const P he m hc hd q]

def rot (x : Pt F) (u v : F) (z : Pt F) : Pt F :=
  ((z.1 * x.1† + z.2 * x.2†) * v, (z.1 * x.2 + -(z.2 * x.1)) * u)

def rotInv (x : Pt F) (u v : F) (y : Pt F) : Pt F :=
  (y.1 * x.1 * u + y.2 * x.2† * v, y.1 * x.2 * u + -(y.2 * x.1† * v))

theorem rot_unitary (x z w : Pt F) {u v : F} (eu : u† = v) (ev : v† = u) :
    h (rot x u v z) (rot x u v w) = h z w * (h x x * (u * v)) := by
  have a : h (rot x u v z) (rot x u v w) =
      (z.1 * x.1† + z.2 * x.2†) * (w.1 * x.1† + w.2 * x.2†)† * (v * v†) +
      (z.1 * x.2 + -(z.2 * x.1)) * (w.1 * x.2 + -(w.2 * x.1))† * (u * u†) := by fring [h, rot]
  rw [a, ev, eu]
  fring [h]

theorem model_orbits : Homogeneous (Q : Pt F → Pt F → Prop) pe := by
  intro x
  rcases decP x po with p | p
  · refine ⟨fun a b => b = a, po, ⟨fun a => ⟨a, rfl⟩, fun b => ⟨b, rfl⟩, ?_⟩, p.symm,
      .inr fun ⟨z, _, b⟩ => not_Q_po z b, fun z a n => n (p.trans a)⟩
    intro a b c d ac bd
    rw [ac, bd]
  · obtain ⟨t, ht⟩ := Fld.pyth x.1 x.2
    have ht' : t * t† = h x x := ht
    have t0 : t ≠ 𝟘 := fun a => norm_ne p (by rw [← ht', a, zero_mul])
    obtain ⟨u, hu⟩ : ∃ u, t * u = 𝟙 := ⟨_, mulI t0⟩
    obtain ⟨v, hv⟩ : ∃ v, t† * v = 𝟙 := ⟨_, mulI (cj_ne t0)⟩
    have ev : v† = u := by
      have a : (t† * v)† = 𝟙 := by rw [hv, cj1]
      rw [cjM, cjJ] at a
      exact mul_cancel t0 (a.trans hu.symm)
    have eu : u† = v := by rw [← ev, cjJ]
    have one : h x x * (u * v) = 𝟙 := by
      have a : t * t† * (u * v) = t * u * (t† * v) := by fring
      rw [← ht', a, hu, hv, mul1]
    have uni (z w : Pt F) : h (rot x u v z) (rot x u v w) = h z w := by
      rw [rot_unitary x z w eu ev, one, mul1]
    have right (y : Pt F) : rot x u v (rotInv x u v y) = y := by
      refine pair_eq ?_ ?_
      · have a : ((rotInv x u v y).1 * x.1† + (rotInv x u v y).2 * x.2†) * v =
            y.1 * (h x x * (u * v)) := by fring [h, rotInv]
        rw [a, one, mul1]
      · have a : ((rotInv x u v y).1 * x.2 + -((rotInv x u v y).2 * x.1)) * u =
            y.2 * (h x x * (u * v)) := by fring [h, rotInv]
        rw [a, one, mul1]
    have left (z : Pt F) : rotInv x u v (rot x u v z) = z := by
      refine pair_eq ?_ ?_
      · have a : (rot x u v z).1 * x.1 * u + (rot x u v z).2 * x.2† * v =
            z.1 * (h x x * (u * v)) := by fring [h, rot]
        rw [a, one, mul1]
      · have a : (rot x u v z).1 * x.2 * u + -((rot x u v z).2 * x.1† * v) =
            z.2 * (h x x * (u * v)) := by fring [h, rot]
        rw [a, one, mul1]
    have img : sm t pe = rot x u v x := by
      refine pair_eq ?_ ?_
      · have a : (x.1 * x.1† + x.2 * x.2†) * v = h x x * v := rfl
        have b : t * t† * v = t * (pe : Pt F).1 * (t† * v) := by fring [pe]
        rw [a, ← ht', b, hv, mul1]
      · fring [pe]
    refine ⟨fun z y => y = rot x u v z, sm t pe, ⟨fun z => ⟨_, rfl⟩, fun y => ⟨_, (right y).symm⟩, ?_⟩,
      img, radial_sm t pe, fun z a n => n ?_⟩
    · intro a b c d ac bd
      show h a b = -𝟙 ↔ h c d = -𝟙
      rw [ac, bd, uni]
    · rw [← left x, ← left z, ← a, ← img]

theorem model_slide : ∃ M, Slide (Q : Pt F → Pt F → Prop) pf M ∧ M po pe := by
  refine ⟨fun x y => y = ad x pe, ⟨parallel_of (fun x => ⟨_, rfl⟩)
    (fun y => ⟨(y.1 + -𝟙, y.2), pair_eq (by fring [pe]) (by fring [pe])⟩) ?_, ?_⟩,
    pair_eq (by fring [po, pe]) (by fring [po, pe])⟩
  · intro k x y u v a b
    rw [a, b, h_ad_left, h_ad_left]
    exact ⟨fun p => by rw [p], add_right_cancel⟩
  · intro x y a
    rw [a]
    refine (same_iff' pf_ne).mpr ?_
    rw [h_pf, h_pf]
    fring [ad, pe]

end Concise.ClaudeModel

/-! ## NativeIncidenceGrid -/
noncomputable section

namespace Concise.NativeIncidencePlane
variable {X : Type}

def Corner (P : X → X → Prop) (e f d : X) : Prop :=
  Same P e e d ∧ Same P f f d

def Grid (P : X → X → Prop) (e f a b z : X) : Prop :=
  Radial P e a ∧ Radial P e b ∧ Same P e a z ∧
    ∃ d w, Corner P e f d ∧ Radial P d w ∧ Same P e b w ∧ Same P f z w

end Concise.NativeIncidencePlane

end

/-! ## NativePlaneArithmetic -/
noncomputable section

namespace Concise.NativeIncidencePlane
variable {X : Type}

def Plus (P : X → X → Prop) (e f a b c : X) : Prop :=
  Radial P e c ∧ ∃ z d, Grid P e f a b z ∧ Corner P e f d ∧ Same P d z c

def Times (P : X → X → Prop) (e f a b c : X) : Prop :=
  ∃ z w, Grid P e f a c z ∧ Grid P e f e b w ∧ Radial P w z

def Difference (P : X → X → Prop) (e f a b c : X) : Prop := Plus P e f b c a

def Opposite (P : X → X → Prop) (e f a b : X) : Prop :=
  ∃ o, Origin P o ∧ Plus P e f a b o

def Inverse (P : X → X → Prop) (e f a b : X) : Prop := Times P e f a b e

def Conjugate (P : X → X → Prop) (e f a b : X) : Prop :=
  Radial P e a ∧ Radial P e b ∧ ∀ w, Radial P e w →
    (P w a ↔ ∃ c, Times P e f w b c ∧ Opposite P e f e c)

end Concise.NativeIncidencePlane

end

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation

/-! ## ReturnSubplaneClosure -/
section
open NativeIncidencePlane (Grid Plus Times)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c z : X}
variable {U : X → Prop}

/-- A predicate containing the unit and closed under the indicated
    geometric constructions. A square includes every one of its roots.
    These clauses describe a test predicate in a leastness theorem. -/
def gp_closed (Q : X → X → Prop) (e f o : X) (U : X → Prop) :=
  U e ∧
  (∀ {a b c}, U a → U b → Plus Q e f a b c → U c) ∧
  (∀ {a b}, U a → Plus Q e f a b o → U b) ∧
  (∀ {a b c}, U a → U b → Times Q e f a b c → U c) ∧
  (∀ {a b}, U a → Times Q e f a b e → U b) ∧
  (∀ {a b}, U a → Times Q e f b b a → U b) ∧
  ∀ {a b z}, U a → U b → Grid Q e f a b z → U z

end

/-! ## ReturnInducedLeast -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c x u t : X}
variable {U : X → Prop}

/-- The intersection is a predicate on the original point type. -/
def idc_core (Q : X → X → Prop) (e f o x : X) :=
  ∀ U, gp_closed Q e f o U → U x

theorem idc_unit (Q : X → X → Prop) (e f o : X) : idc_core Q e f o e :=
  fun _ c => c.1

theorem idc_closed (Q : X → X → Prop) (e f o : X) :
    gp_closed Q e f o (idc_core Q e f o) :=
  ⟨idc_unit Q e f o,fun a b t _ u => u.2.1 (a _ u) (b _ u) t,
    fun a t _ u => u.2.2.1 (a _ u) t,
    fun a b t _ u => u.2.2.2.1 (a _ u) (b _ u) t,
    fun a t _ u => u.2.2.2.2.1 (a _ u) t,
    fun a t _ u => u.2.2.2.2.2.1 (a _ u) t,
    fun a b t _ u => u.2.2.2.2.2.2 (a _ u) (b _ u) t⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-! ## NativePlaneAddition -/
noncomputable section

namespace Concise.NativeIncidencePlane
variable {X : Type}

def AddPoint (P : X → X → Prop) (e f x y z : X) : Prop :=
  ∃ a b c d u v, Grid P e f a b x ∧ Grid P e f c d y ∧
    Plus P e f a c u ∧ Plus P e f b d v ∧ Grid P e f u v z

end Concise.NativeIncidencePlane

end

/-! ## NativePlaneKernels -/
noncomputable section

namespace Concise.NativeIncidencePlane
variable {X : Type}

def Reciprocal (P : X → X → Prop) (e f a z : X) : Prop :=
  (Origin P a ∧ Origin P z) ∨ Inverse P e f a z

end Concise.NativeIncidencePlane

end

/-! ## NativeStepMark -/
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial Grid)
variable {X : Type} {Q : X → X → Prop} {e f a b z w : X}

def Projection (Q : X → X → Prop) (e f : X) :=
  ∀ a b z t, Grid Q e f a b z → ¬ (Origin Q a ∧ Radial Q f z) →
    Radial Q e t → ∃ u y, Grid Q e f t y u ∧ Radial Q u z ∧
      ∀ z' v w, Grid Q e f a b z' → Grid Q e f t v w → Radial Q w z' → v=y

end Concise.NativeIncidenceDiagram

/-! ## NativeStepRay -/
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial Grid Times)
variable {X : Type} {Q : X → X → Prop} {e f : X}

/-- A point is certified vertical when both its first label is zero
and its ray contains f. A projection is required whenever these two
tests cannot hold together. Heights agree even if another representative
of the input grid is used. -/
structure Rays (Q : X → X → Prop) (e f : X) : Prop where
  unit : ¬ Origin Q e
  mark : ∀ o, Origin Q o → Grid Q e f o e f
  sectionAt : ∀ a b z t, Grid Q e f a b z → ¬ (Origin Q a ∧ Radial Q f z) →
    Radial Q e t → ∃ u y, Grid Q e f t y u ∧ Radial Q u z ∧
      ∀ z' v w, Grid Q e f a b z' → Grid Q e f t v w → Radial Q w z' → v=y

namespace Rays
variable (h : Rays Q e f)
include h

private theorem height {a b z t u y z' v w : X}
    (hg : Grid Q e f a b z) (hn : ¬ Origin Q a) (hu : Grid Q e f t y u)
    (hr : Radial Q u z) (hg' : Grid Q e f a b z') (hw : Grid Q e f t v w)
    (hs : Radial Q w z') : y=v := by
  obtain ⟨_,_,_,_,eq⟩ := h.sectionAt a b z t hg (fun hc => hn hc.1) hu.1
  exact (eq _ _ _ hg hu hr).trans (eq _ _ _ hg' hw hs).symm

omit h in
private theorem flip {w z : X} (r : Radial Q w z) : Radial Q z w :=
  r.elim (fun h => .inl h.symm) (fun h => .inr (fun ⟨a,u,v⟩ => h ⟨a,v,u⟩))

theorem single {x y u v : X} (hu : Times Q e f x y u) (hv : Times Q e f x y v) : u=v := by
  obtain ⟨_,_,g,j,r⟩ := hu
  obtain ⟨_,_,g',j',r'⟩ := hv
  exact h.height j h.unit g (flip r) j' g' (flip r')

end Rays

end Concise.NativeIncidenceDiagram

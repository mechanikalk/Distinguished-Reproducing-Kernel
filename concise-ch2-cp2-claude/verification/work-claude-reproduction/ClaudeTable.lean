import ClaudeStart
import ClaudeReproduce

/-! The relational cubic table on the model plane is the kernel. The table is defined through
dilations, probe sums and a pairing, each quantified over relations. Each is computed here: a
dilation is multiplication by a scalar, a probe sum is addition, and the pairing is the Hermitian
form. So the label of the table at `(x, y)` is the axis point with coordinate `(1 + h x y)³`. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Concise.ClaudeModel
open Fld
open Concise.NativeIncidencePlane (Origin Radial Same)
open Concise.NativeIncidenceDiagram.LocalBook (SameRow)
open Concise.NativeIncidenceDiagram.LocalBook.Profile
  (Dilation ProjectiveScale ProjectivePairing ProbeSum IntrinsicSum ProjectivePlus ProjectiveTimes)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed (Cube Dual)

variable {F : Type} [Fld F]

/-- The point of the unit axis with a given coordinate. -/
def ax (a : F) : Pt F := (a, 𝟘)

theorem ax_sm (a : F) : sm a pe = ax a := pair_eq (mul1 a) (mul_zero a)

theorem ax_inj {a b : F} (p : ax a = ax b) : a = b := congrArg Prod.fst p

theorem radial_ax (a : F) : Radial Q pe (ax a) := by
  rw [← ax_sm]; exact radial_sm a pe

theorem radial_ax_iff {x : Pt F} : Radial Q pe x ↔ ∃ a, x = ax a :=
  ⟨fun r => by
    obtain ⟨c, hc⟩ := dep pe_ne (radial_det r)
    exact ⟨c, hc.trans (ax_sm c)⟩, fun ⟨a, e⟩ => e ▸ radial_ax a⟩

theorem det_swap (x y : Pt F) : det y x = -det x y := by fring [det]

theorem h_conj (x a : Pt F) : h x a = (h a x)† := by fring [h]

theorem h_perp_left (k : Pt F) : h (perp k) k = 𝟘 := by
  rw [h_conj, h_perp, cj0]

theorem eq_of_coords {u v : Pt F} (p : h u pe = h v pe) (q : h u pf = h v pf) : u = v := by
  rw [h_pe, h_pe] at p
  rw [h_pf, h_pf] at q
  exact pair_eq p q

/-- A relation that carries equal `k` coordinates to equal `k` coordinates, keeps every point on
its own line through the origin and fixes the origin is multiplication by one scalar. -/
theorem scal_of {M : Pt F → Pt F → Prop} (tot : ∀ x, ∃ y, M x y)
    (C : ∀ {k x y u v : Pt F}, k ≠ po → M x u → M y v → h x k = h y k → h u k = h v k)
    (R : ∀ {x u : Pt F}, M x u → det x u = 𝟘) (Z : ∀ {u : Pt F}, M po u → u = po) :
    ∃ c, ∀ x u, M x u → u = sm c x := by
  have cst {x y u v : Pt F} {c d : F} (m1 : M x u) (m2 : M y v) (e1 : u = sm c x)
      (e2 : v = sm d y) (hd : det x y ≠ 𝟘) : c = d := by
    have dn : ((x.1 + -y.1, x.2 + -y.2) : Pt F) ≠ po := fun p => by
      have a : x.1 = y.1 := sub_eq (congrArg Prod.fst p)
      have b : x.2 = y.2 := sub_eq (congrArg Prod.snd p)
      apply hd
      show x.1 * y.2 + -(x.2 * y.1) = 𝟘
      rw [a, b]; fring
    have a : h x (perp (x.1 + -y.1, x.2 + -y.2)) = h y (perp (x.1 + -y.1, x.2 + -y.2)) := by
      fring [h, perp]
    have b := C (perp_ne dn) m1 m2 a
    rw [e1, e2, h_sm_left, h_sm_left, ← a] at b
    have k : h x (perp (x.1 + -y.1, x.2 + -y.2)) = det x y := by fring [h, perp, det]
    rw [k, mulC c, mulC d] at b
    exact mul_cancel hd b
  obtain ⟨ue, he⟩ := tot pe
  obtain ⟨c, hc⟩ := dep pe_ne (R he)
  obtain ⟨uf, hf⟩ := tot pf
  obtain ⟨c', hc'⟩ := dep pf_ne (R hf)
  have ef : det (pe : Pt F) pf ≠ 𝟘 := by
    have a : det (pe : Pt F) pf = 𝟙 := by fring [det, pe, pf]
    rw [a]; exact Fld.one_ne_zero
  have cc : c = c' := cst he hf hc hc' ef
  refine ⟨c, fun x u m => ?_⟩
  rcases decP x po with p | p
  · rw [p] at m ⊢
    rw [Z m]
    exact pair_eq (mul_zero c).symm (mul_zero c).symm
  · obtain ⟨d, hd⟩ := dep p (R m)
    rcases Fld.dec (det pe x) 𝟘 with q | q
    · have x2 : x.2 = 𝟘 := by
        have a : det pe x = x.2 := by fring [det, pe]
        exact a.symm.trans q
      have x1 : x.1 ≠ 𝟘 := fun a => p (pair_eq a x2)
      have fx : det pf x ≠ 𝟘 := by
        have a : det pf x = -x.1 := by fring [det, pf]
        rw [a]
        exact fun b => x1 (neg_inj (b.trans neg_zero.symm))
      rw [hd, ← cst hf m hc' hd fx, cc]
    · rw [hd, ← cst he m hc hd q]

/-- Every dilation is multiplication by a scalar. -/
theorem dil_scal {T : Pt F → Pt F → Prop} (d : Dilation Q T) : ∃ c, ∀ x u, T x u → u = sm c x := by
  have C {k x y u v : Pt F} (hk : k ≠ po) (a : T x u) (b : T y v) (e : h x k = h y k) :
      h u k = h v k :=
    (same_iff' hk).mp (d.compatible (not_origin.mpr hk) ((same_iff' hk).mpr e) a b)
  have R {x u : Pt F} (a : T x u) : det x u = 𝟘 := radial_det (d.ray a)
  refine scal_of d.total C R fun {u} a => ?_
  have key (k : Pt F) (hk : k ≠ po) : h u k = 𝟘 := by
    obtain ⟨v, hv⟩ := d.total (perp k)
    obtain ⟨c, hc⟩ := dep (perp_ne hk) (R hv)
    have e : h po k = h (perp k) k := by rw [h_po, h_perp_left]
    have b := C hk a hv e
    rw [hc, h_sm_left, h_perp_left, mul_zero] at b
    exact b
  exact eq_of_coords ((key pe pe_ne).trans (h_po pe).symm) ((key pf pf_ne).trans (h_po pf).symm)

theorem scal_dil (c : F) : Dilation Q (fun x y : Pt F => y = sm c x) :=
  ⟨fun x => ⟨_, rfl⟩, fun {x y} e => e ▸ radial_sm c x, fun {k x y u v} nk s a b => by
    have hk := not_origin.mp nk
    rw [a, b]
    refine (same_iff' hk).mpr ?_
    rw [h_sm_left, h_sm_left, (same_iff' hk).mp s]⟩

theorem times_iff {x y z : Pt F} :
    ProjectiveTimes Q pe x y z ↔ ∃ a b, x = ax a ∧ y = ax b ∧ z = ax (a * b) := by
  constructor
  · rintro ⟨rx, ry, _, T, d, t1, t2⟩
    obtain ⟨a, rfl⟩ := radial_ax_iff.mp rx
    obtain ⟨b, rfl⟩ := radial_ax_iff.mp ry
    obtain ⟨c, hc⟩ := dil_scal d
    have ca : a = c := ax_inj ((hc _ _ t1).trans (ax_sm c))
    refine ⟨a, b, rfl, rfl, ?_⟩
    rw [hc _ _ t2, ca]
    exact pair_eq rfl (mul_zero c)
  · rintro ⟨a, b, rfl, rfl, rfl⟩
    exact ⟨radial_ax a, radial_ax b, radial_ax _, _, scal_dil a, (ax_sm a).symm,
      pair_eq rfl (mul_zero a).symm⟩

theorem h_ad_right (x y k : Pt F) : h k (ad x y) = h k x + h k y := by fring [h, ad]

/-- A probe sum is addition. -/
theorem probe_add {T : Pt F → Pt F → Pt F → Prop} (p : ProbeSum Q T) {a b : F} {z : Pt F}
    (t : T (ax a) (ax b) z) : h z pe = a + b := by
  have o0 : Origin Q (po : Pt F) := origin_iff'.mpr rfl
  have C {k x u y v z w : Pt F} (hk : k ≠ po) (e1 : h x k = h u k) (e2 : h y k = h v k)
      (t1 : T x y z) (t2 : T u v w) : h z k = h w k :=
    (same_iff' hk).mp (p.compatible (not_origin.mpr hk) ((same_iff' hk).mpr e1)
      ((same_iff' hk).mpr e2) t1 t2)
  have fn {x y z w : Pt F} (t1 : T x y z) (t2 : T x y w) : z = w :=
    eq_of_coords (C pe_ne rfl rfl t1 t2) (C pf_ne rfl rfl t1 t2)
  rcases Fld.dec b 𝟘 with hb | hb
  · rw [hb] at t ⊢
    rw [fn t ((p.zero o0 (ax a)).2), add0]
    exact h_pe _
  · obtain ⟨w, hw⟩ := p.total (a, 𝟙) (ax b)
    -- the two points are independent, so their probe sum is the vector sum
    have d1 : det ((a, 𝟙) : Pt F) (w.1 + -(a + b), w.2 + -𝟙) = 𝟘 := by
      have e := C (perp_ne (x := ((a, 𝟙) : Pt F)) (fun q => Fld.one_ne_zero (congrArg Prod.snd q)))
        ((h_perp _).trans (h_po _).symm) rfl hw (p.zero o0 (ax b)).1
      rw [h_perp_det, h_perp_det] at e
      have k : det ((a, 𝟙) : Pt F) (w.1 + -(a + b), w.2 + -𝟙) =
          det ((a, 𝟙) : Pt F) w + -det ((a, 𝟙) : Pt F) (ax b) := by fring [det, ax]
      rw [k, e, addN]
    have d2 : det (ax b) (w.1 + -(a + b), w.2 + -𝟙) = 𝟘 := by
      have e := C (perp_ne (x := ax b) (fun q => hb (congrArg Prod.fst q)))
        rfl ((h_perp _).trans (h_po _).symm) hw (p.zero o0 ((a, 𝟙) : Pt F)).2
      rw [h_perp_det, h_perp_det] at e
      have k : det (ax b) (w.1 + -(a + b), w.2 + -𝟙) =
          det (ax b) w + -det (ax b) ((a, 𝟙) : Pt F) := by fring [det, ax]
      rw [k, e, addN]
    have dz : ((w.1 + -(a + b), w.2 + -𝟙) : Pt F) = po := by
      rcases decP ((w.1 + -(a + b), w.2 + -𝟙) : Pt F) po with q | q
      · exact q
      · obtain ⟨c, hc⟩ := dep q ((det_swap _ _).trans (by rw [d1, neg_zero]))
        obtain ⟨c', hc'⟩ := dep q ((det_swap _ _).trans (by rw [d2, neg_zero]))
        have i : det ((a, 𝟙) : Pt F) (ax b) = -b := by fring [det, ax]
        have i' : det ((a, 𝟙) : Pt F) (ax b) = 𝟘 := by rw [hc, hc']; fring [det, sm]
        exact absurd (neg_inj ((i.symm.trans i').trans neg_zero.symm)) hb
    have w1 : w.1 = a + b := sub_eq (congrArg Prod.fst dz)
    have e := C pe_ne (x := ax a) (u := ((a, 𝟙) : Pt F)) (by rw [h_pe, h_pe]; rfl) rfl t hw
    rw [e, h_pe, w1]

theorem add_probe : ProbeSum Q (fun x y z : Pt F => z = ad x y) :=
  ⟨fun x y => ⟨_, rfl⟩, fun {o} ho x => by
    rw [origin_iff'.mp ho]
    exact ⟨pair_eq (zero_add _).symm (zero_add _).symm, pair_eq (add0 _).symm (add0 _).symm⟩,
    fun {k x u y v z w} nk s1 s2 t1 t2 => by
      have hk := not_origin.mp nk
      rw [t1, t2]
      refine (same_iff' hk).mpr ?_
      rw [h_ad_left, h_ad_left, (same_iff' hk).mp s1, (same_iff' hk).mp s2]⟩

theorem plus_iff {x y z : Pt F} :
    ProjectivePlus Q pe x y z ↔ ∃ a b, x = ax a ∧ y = ax b ∧ z = ax (a + b) := by
  constructor
  · rintro ⟨rx, ry, rz, T, p, t⟩
    obtain ⟨a, rfl⟩ := radial_ax_iff.mp rx
    obtain ⟨b, rfl⟩ := radial_ax_iff.mp ry
    obtain ⟨c, rfl⟩ := radial_ax_iff.mp rz
    have e := probe_add p t
    rw [h_pe] at e
    exact ⟨a, b, rfl, rfl, congrArg ax e⟩
  · rintro ⟨a, b, rfl, rfl, rfl⟩
    exact ⟨radial_ax a, radial_ax b, radial_ax _, _, add_probe, pair_eq rfl (add0 𝟘).symm⟩

theorem scale_iff {s y v : Pt F} :
    ProjectiveScale Q pe s y v ↔ ∃ c, s = ax c ∧ v = sm c y := by
  constructor
  · rintro ⟨_, T, w, d, t1, t2, r⟩
    obtain ⟨c, hc⟩ := dil_scal d
    exact ⟨c, (hc _ _ t1).trans (ax_sm c), (row_inj r).symm.trans (hc _ _ t2)⟩
  · rintro ⟨c, rfl, rfl⟩
    exact ⟨radial_ax c, _, _, scal_dil c, (ax_sm c).symm, rfl, fun _ => Iff.rfl⟩

theorem h_ax (a c : F) : h (ax a) (ax c) = a * c† := by fring [h, ax]

/-- The pairing is the Hermitian form. -/
theorem pairing_iff {x y z : Pt F} : ProjectivePairing Q pe x y z ↔ z = ax (h x y) := by
  constructor
  · rintro ⟨rz, S⟩
    obtain ⟨ζ, rfl⟩ := radial_ax_iff.mp rz
    have use (c : F) : ζ * c† = -𝟙 ↔ c† * h x y = -𝟙 := by
      have a := S (ax c) (sm c y) (scale_iff.mpr ⟨c, rfl, rfl⟩)
      have b : Q (ax ζ) (ax c) ↔ ζ * c† = -𝟙 := by show h _ _ = _ ↔ _; rw [h_ax]
      have b' : Q x (sm c y) ↔ c† * h x y = -𝟙 := by show h _ _ = _ ↔ _; rw [h_sm_right]
      exact b.symm.trans (a.trans b')
    refine congrArg ax ?_
    have hit {p : F} (hp : p ≠ 𝟘) : ∃ c : F, c† * p = -𝟙 ∧ c† ≠ 𝟘 := by
      obtain ⟨i, hi⟩ : ∃ i, p * i = 𝟙 := ⟨_, mulI hp⟩
      refine ⟨(-i)†, ?_, ?_⟩
      · have a : (-i)†† * p = -(p * i) := by fring
        rw [a, hi]
      · rw [cjJ]
        exact fun q => Fld.one_ne_zero (by rw [← hi, neg_inj (q.trans neg_zero.symm), mul_zero])
    rcases Fld.dec (h x y) 𝟘 with p | p
    · rcases Fld.dec ζ 𝟘 with q | q
      · rw [p, q]
      · obtain ⟨c, hc, _⟩ := hit q
        have e := (use c).mp ((mulC _ _).trans hc)
        rw [p, mul_zero] at e
        exact absurd e.symm neg_one_ne_zero
    · obtain ⟨c, hc, c0⟩ := hit p
      have e := (use c).mpr hc
      exact mul_cancel c0 (((mulC _ _).trans e).trans hc.symm)
  · rintro rfl
    refine ⟨radial_ax _, fun s v sc => ?_⟩
    obtain ⟨c, rfl, rfl⟩ := scale_iff.mp sc
    show h _ _ = _ ↔ h _ _ = _
    rw [h_ax, h_sm_right, mulC]

theorem cube_iff {a z : Pt F} : Cube Q pe a z ↔ ∃ α, a = ax α ∧ z = ax (cu α) := by
  constructor
  · rintro ⟨b, t1, t2⟩
    obtain ⟨α, β, rfl, e, rfl⟩ := times_iff.mp t1
    obtain ⟨γ, δ, e1, e2, rfl⟩ := times_iff.mp t2
    refine ⟨α, rfl, ?_⟩
    rw [← ax_inj e1, ← ax_inj e2, ← ax_inj e]
    rfl
  · rintro ⟨α, rfl, rfl⟩
    exact ⟨ax (α * α), times_iff.mpr ⟨α, α, rfl, rfl, rfl⟩, times_iff.mpr ⟨_, α, rfl, rfl, rfl⟩⟩

/-- The label of the compact table at `(x, y)` is the kernel value, placed on the unit axis. -/
theorem dual_iff {x y z : Pt F} :
    Dual Q pe true x y z ↔ z = ax (kk (up x) (up y)) := by
  rw [kk_up]
  constructor
  · rintro ⟨a, ⟨p, pp, pl⟩, c⟩
    have pl' : ProjectivePlus Q pe pe p a := pl
    have c' : Cube Q pe a z := c
    rw [pairing_iff.mp pp] at pl'
    obtain ⟨u, v, e1, e2, rfl⟩ := plus_iff.mp pl'
    obtain ⟨α, e3, rfl⟩ := cube_iff.mp c'
    have u1 : u = 𝟙 := (ax_inj e1).symm
    rw [← ax_inj e3, ← ax_inj e2, u1]
  · rintro rfl
    exact ⟨ax (𝟙 + h x y), ⟨ax (h x y), pairing_iff.mpr rfl,
      (plus_iff.mpr ⟨𝟙, h x y, rfl, rfl, rfl⟩ : ProjectivePlus Q pe pe _ _)⟩,
      (cube_iff.mpr ⟨_, rfl, rfl⟩ : Cube Q pe _ _)⟩

/-- Each cell of the table has exactly one label. -/
theorem dual_unique {x y z w : Pt F} (a : Dual Q pe true x y z) (b : Dual Q pe true x y w) :
    z = w := (dual_iff.mp a).trans (dual_iff.mp b).symm

#print axioms dil_scal
#print axioms times_iff
#print axioms plus_iff
#print axioms pairing_iff
#print axioms cube_iff
#print axioms dual_iff
end Concise.ClaudeModel

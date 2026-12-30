import RowReadings

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

/-! ## RHLiveDirection -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k l p r s t u v x y z : X}
variable {g h : X}
variable {A : X → X → Prop}

/-- If a live point is silent at both e and k, then k lies
    on e. This covers the case where normalization at e fails. -/
theorem live_common (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q) (ee : Q e e) (fs : Q f s)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (kt : Q k t) (ix : Q i x)
    (fi : Contact.A Q f i)
    (ki : ∀ a, Contact.A Q k a → ¬ Q i a)
    (kj : ∀ a, Contact.A Q k a → ¬ Q j a) : Contact.A Q i j := by
  have dir := echo_line sym p fs fi ix
  have ek := (perp k).1.mpr (fun a fa ka =>
    echo_quiet sym p ix ki ((dir a).mp fa) (.inl am_refl) (sym _ _ ka))
  exact (dir j).mp ((perp j).2.mpr
    (fun a ea => kj a ((echo_line sym p ee ek kt a).mp ea)))

/-- All live points silent at a given k are on one direction.
    The two normalizations use actual contact witnesses. -/
theorem live_direction (r : ∀ k x, Q k x ↔ EchoContact Q k x) (zero : Origin Q o) (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (change : ¬ ∀ x y, Q x y → Q x x)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b)
    (de : Q d e) (df : Q d f)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (kt : Q k t)
    (ki : ∀ a, Contact.A Q k a → ¬ Q i a)
    (kj : ∀ a, Contact.A Q k a → ¬ Q j a) : Contact.A Q i j := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have fs := sym _ _ df
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    echo_quiet sym p fs quiet fb (.inl am_refl) (sym _ _ eb)
  have perp := silence_perp r zero ee fs fe probe both
  have cover := silence_cover sym p ee probe (fun x => (perp x).2)
  rcases echo_cases sym p ee i with blank|⟨a,ia⟩
  · exact .inr (fun h => Exists.elim h (fun b g => blank b g.1))
  rcases echo_cases sym p ee j with blank|⟨b,jb⟩
  · exact .inr (fun h => Exists.elim h (fun c g => blank c g.2))
  rcases cover k with fk|⟨l,le,lk⟩
  · have dir := echo_line sym p fs fk kt
    have ei := (perp i).1.mpr (fun u fu => ki u ((dir u).mp fu))
    have ej := (perp j).1.mpr (fun u fu => kj u ((dir u).mp fu))
    exact (echo_line sym p ee ei ia j).mp ej
  rcases cover i with fi|⟨x,xe,xi⟩
  · exact live_common sym p ee fs perp kt ia fi ki kj
  rcases cover j with fj|⟨y,ye,yj⟩
  · exact local_incidence (live_common sym p ee fs perp kt jb fj kj ki)
  have dir := echo_line sym p le lk kt
  have xy := live_normal r zero ee probe change law eq quiet de df both le xe ye
    (fun u lu => echo_quiet sym p ia ki (local_incidence xi) ((dir u).mp lu))
    (fun u lu => echo_quiet sym p jb kj (local_incidence yj) ((dir u).mp lu))
  have xj := (echo_line sym p xe (show Contact.A Q x y from .inl (am_rev xy)) ye j).mpr yj
  exact (echo_line sym p xe xi ia j).mp xj

/-- For off-direction inputs a shared reading cannot be blank,
    so the common reading supplies a common contact. -/
theorem live_contacts (r : ∀ k x, Q k x ↔ EchoContact Q k x) (zero : Origin Q o) (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (change : ¬ ∀ x y, Q x y → Q x x)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b)
    (de : Q d e) (df : Q d f)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (a b : X) (off : ¬ Contact.A Q a b) : ∃ t, Q a t ∧ Q b t := by
  obtain ⟨k,t,kt,same⟩ := eq a b
  rcases probe k a with ⟨l,kl,al⟩|miss
  · exact ⟨l,al,(same l kl).mp al⟩
  exact (off (live_direction r zero ee probe change law eq quiet de df both kt miss
    (fun i ki bi => miss i ki ((same i ki).mpr bi)))).elim

end

/-! ## RHSilenceExchange -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k n r t u v w x y z : X}
variable {A : X → X → Prop}

/-- Two left inverses of the same argument agree. -/
theorem silence_cancel (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (ay : CrossReading Q e f d a y o) (by' : CrossReading Q e f d b y o)
    (yc : CrossReading Q e f d y c o) : Contact.Row Q a b := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have oa := silence_assoc r ee fe probe both de df assoc yc ay (silence_zero zero perp ay.1)
  have ob := silence_assoc r ee fe probe both de df assoc yc by' (silence_zero zero perp by'.1)
  exact diag_unique r both de df oa ob

/-- Commutation of the unnormalized diagonal sum. The proof
    works on rows, before either of the two motions is defined. -/
theorem silence_exchange (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (fill : ∀ a b, Contact.A Q e a → Contact.A Q e b → ∃ c, CrossReading Q e f d a b c)
    (comm : hs_pair_order Q)
    (opposite : CrossReading Q e f d e n o)
    (ab : CrossReading Q e f d a b c) (ba : CrossReading Q e f d b a v) : Contact.Row Q c v := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have fe := (perp e).1.mp (.inl am_refl)
  obtain ⟨_,_,pair,neg⟩ := silence_negative r zero ee fe both de df comm opposite
  obtain ⟨x,ax⟩ := pair.1.1 a
  obtain ⟨y,by'⟩ := pair.1.1 b
  obtain ⟨z,cz⟩ := pair.1.1 c
  obtain ⟨w,zw⟩ := pair.1.1 z
  have xy := corner_pair sym pair ax by' cz ab
  obtain ⟨u,au⟩ := fill a z ab.1 xy.2.2.1
  have oy := silence_assoc r ee fe probe both de df assoc xy (neg a x ab.1 ax) au
  have uy := diag_unique r both de df oy (silence_blank sym norm zero fe probe de df xy.2.1)
  have ay := corner_name au am_refl am_refl uy
  have vz := silence_assoc r ee fe probe both de df assoc ay ba (neg b y ab.2.1 by')
  exact silence_cancel r zero ee fe probe both de df assoc perp
    (neg c z ab.2.2.1 cz) vz (neg z w xy.2.2.1 zw)

end

/-! ## RHSilenceLive -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k n r t u v w x y : X}
variable {h : X}
variable {A H : X → X → Prop}

/-- The unit and its image have a live sum. Intersect the two
    positive tests and read that intersection along its own direction.
    A normalizing contact there rules out a blank result. -/
theorem silence_live (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (pair : sc_pair Q H H) (fu : Contact.A Q f u) (fv : Contact.A Q f v)
    (uv : H u v) (hit : Q u v) (ea : H e a) :
    ∃ c t, CrossReading Q e f d e a c ∧ Q c t := by
  have off := echo_off sym norm ee fe (.inl am_refl) fv ee (sym _ _ hit)
  obtain ⟨k,ek,vk⟩ := join e v off
  have ke := sym _ _ ek
  have kv := sym _ _ vk
  obtain ⟨t,kt,dir,_⟩ := normalize_target sym norm ke
  have along := (dir k).mp (.inl am_refl)
  obtain ⟨c,ec,kc⟩ := echo_project sym norm zero ke
    (x:=k) (.inl ⟨t,along,kt⟩)
  obtain ⟨w,vw⟩ := pair.1.1 v
  have uw := silence_square sym norm pair uv hit uv vw
  have wa := (diag_pair sym pair vw ea).mpr ((frame_directional sym).mpr (rb_shift_meet sym vk ek))
  have ku := echo_read sym norm (sym _ _ df) fv kv hit
  refine ⟨c,t,unit k a c ke ?_,(kc t along).mp kt⟩
  exact ⟨.inl am_refl,frame_direction.mpr (pair.1.aligned ea),ec,u,k,fu,
    fun i ki => (uw i).trans (wa i ki),(frame_directional sym).mpr (rb_shift_meet sym ke ee),ku,kc⟩

/-- On a pair of contacting representatives the only possible
    involution is the identity. Its action exchanges the summands
    of a live sum and therefore fixes a positive cell. -/
theorem silence_fixed (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (fill : ∀ a b, Contact.A Q e a → Contact.A Q e b → ∃ c, CrossReading Q e f d a b c)
    (comm : hs_pair_order Q)
    (opposite : CrossReading Q e f d e n o)
    (pair : sc_pair Q H H) (fu : Contact.A Q f u) (fv : Contact.A Q f v)
    (uv : H u v) (hit : Q u v) : Q u u := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨a,ea⟩ := pair.1.1 e
  obtain ⟨b,ab⟩ := pair.1.1 a
  have eb := silence_square sym norm pair uv hit ea ab
  obtain ⟨c,t,h,ct⟩ := silence_live sym norm zero ee ((perp e).1.mp (.inl am_refl))
    join df unit pair fu fv uv hit ea
  obtain ⟨i,ci⟩ := pair.1.1 c
  have swapped := corner_name (corner_pair sym pair ea ab ci h) am_refl (am_rev eb) am_refl
  have row := silence_exchange r zero ee perp probe both de df assoc fill comm opposite h swapped
  have eq := echo_pin sym norm (repeat_paired.mpr pair) ci uv ct ((row t).mp ct)
  exact (eq u).mpr (sym _ _ hit)

/-- A second unit is recovered from the comparisons on its
    direction. No self-contact of the initial representative is used. -/
theorem silence_second (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (comm : hs_pair_order Q) :
    ∃ u, Contact.A Q f u ∧ Q u u := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have fe := (perp e).1.mp (.inl am_refl)
  have fill := silence_total sym norm zero ee fe probe join de df
  rcases silence_opposite r zero ee fe probe join both de df assoc fill with ff|⟨_,opp⟩
  · exact ⟨f,.inl am_refl,ff⟩
  obtain ⟨_,u,_,pair,fu,fv,uv,hit⟩ := silence_pair sym norm comm (sym _ _ df)
  exact ⟨u,fu,silence_fixed r zero ee perp probe join both de df unit assoc fill comm opp
    pair fu fv uv hit⟩

end

/-! ## RHSilenceRows -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k q r s t u v x y : X}
variable {g h : X}
variable {A : X → X → Prop}

/-- Normalize a positive first reading at the unit. When it is
    silent, both points lie in the second direction already. -/
theorem silence_separate (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (orth : ∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)
    (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (unique : ∀ a u v, CrossReading Q e f d e a u → CrossReading Q e f d e a v → Contact.Row Q u v) :
    ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  intro x y first second
  rcases probe e x with ⟨t,et,xt⟩|silent
  · obtain ⟨_,_,pair,h⟩ := echo_move sym norm ee et (sym _ _ xt)
    obtain ⟨i,ix⟩ := pair.2.1.2.1 x
    obtain ⟨j,jy⟩ := pair.2.1.2.1 y
    have ie := sym _ _ ((pair.2.2 h ix).mpr (sym _ _ xt))
    have je := sym _ _ ((pair.2.2 h jy).mpr (sym _ _ ((first t et).mp xt)))
    have q := sc_swap sym pair
    exact rw_pair_congr q ix jy (silence_unit sym norm zero ee (sym _ _ df)
      probe orth unit unique ie je ((diag_pair sym q ix jy).mp second))
  have fx := (orth x).mpr silent
  have fy := (orth y).mpr (fun i ei yi => silent i ei ((first i ei).mpr yi))
  obtain ⟨u,fu,dir,_⟩ := normalize_target sym norm (sym _ _ df)
  exact echo_separate sym norm fu fx fy (fun i ui =>
    second i (local_incidence ((dir i).mpr (local_incidence ui))))

/-- The perpendicular mark is live. A blank reference would put
    the first unit on its own silent direction. -/
theorem silence_joint (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (ee : Q e e)
    (orth : ∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) :
    ∃ d, Q d e ∧ Q d f := by
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    (orth b).mp fb e (.inl am_refl) (sym _ _ eb)
  rcases echo_cases sym norm ee f with blank|⟨s,fs⟩
  · exact (fe e (.inr (fun h => Exists.elim h (fun i g => blank i g.1))) ee).elim
  obtain ⟨d,ed,fd⟩ := join e f (echo_off sym norm ee fe (.inl am_refl) (.inl am_refl) ee fs)
  exact ⟨d,sym _ _ ed,sym _ _ fd⟩

/-- Mutual perpendicularity and the original two reading laws
    give full row separation. -/
theorem silence_rows (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v) :
    ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  exact silence_separate r zero ee probe (fun x => (perp x).2) df unit
    (silence_unique sym norm zero ee perp de df assoc)

end

/-! ## RHSilenceLaws -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k l p q r t u v x z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- At every joint contact of the new unit, the same two reading
    laws hold. No second choice of an operation is needed. -/
theorem silence_laws (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (fu : Contact.A Q f u) (uu : Q u u) (l : X) (le : Q l e) (lu : Q l u) :
    (∀ k a b, Q k e → CrossReading Q e u k e a b → CrossReading Q e u l e a b) ∧
    (∀ a b z i j, CrossReading Q e u l a b z → CrossReading Q e u l e a i →
      CrossReading Q e u l e z j → CrossReading Q e u l i b j) := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have go {k a b c} (ke : Q k e) (h : CrossReading Q e u k a b c) :=
    silence_transfer r ee perp probe de df unit ke
      (silence_replace sym norm uu (local_incidence fu) (sym _ _ df) h)
  have back {a b c} (h : CrossReading Q e f d a b c) :=
    silence_reverse r zero ee perp probe join both de df unit fu uu le lu h
  exact ⟨fun _ _ _ ke h => back (go ke h),fun a b z i j h p q =>
    back (assoc a b z i j (go le h) (go le p) (go le q))⟩

/-- In the recovered frame the geometrically defined silent
    direction is unchanged, including its separating property. -/
theorem silence_frame (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (comm : hs_pair_order Q) :
    ∃ u, Q u u ∧ (∀ b, Contact.A Q u b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q u i j → Contact.Row Q i j) ∧
    ∀ l, Q l e → Q l u →
    (∀ k a b, Q k e → CrossReading Q e u k e a b → CrossReading Q e u l e a b) ∧
    (∀ a b z i j, CrossReading Q e u l a b z → CrossReading Q e u l e a i →
      CrossReading Q e u l e z j → CrossReading Q e u l i b j) := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have both := silence_rows r zero ee probe perp de df unit assoc
  obtain ⟨u,fu,uu⟩ := silence_second r zero ee perp probe join both de df unit assoc comm
  have dir := echo_line sym norm (sym _ _ df) fu uu
  exact ⟨u,uu,fun b ub => (perp e).1.mp (.inl am_refl) b ((dir b).mpr ub),
    fun i j first second => both i j first (fun t ft => second t ((dir t).mp ft)),
    silence_laws r zero ee perp probe join both de df unit assoc fu uu⟩

end

/-! ## RHSilencePolar -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k l r t u v x : X}
variable {g h : X}
variable {A : X → X → Prop}

/-- One direction is given as the silent set of e. The reverse
    direction follows from exact return, association, and separation. -/
theorem silence_polar (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (orth : ∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)
    (df : Q d f)
    (same : ∀ k a b, Q k e → (∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) →
      (CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b))
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v) :
    ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t) := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    (orth b).mp fb e (.inl am_refl) (sym _ _ eb)
  have both := silence_separate r zero ee probe orth df (silence_forward same)
    (silence_determined sym norm zero ee fe same assoc)
  exact silence_perp r zero ee (sym _ _ df) fe probe both

/-- Conversely, on the represented second inputs, the original
    transfer is an equivalence. This also covers k=e, where only
    blank second readings are possible. -/
theorem silence_exact (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (k a b : X) (ke : Q k e) (rep : ∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) :
    CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b := by
  refine ⟨unit k a b ke,?_⟩
  intro h
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨t,ft,ta⟩ := rep
  have cross : ∃ x, Contact.Agree Q e e x ∧ Contact.Agree Q f t x :=
    echo_cross sym norm zero ee (sym _ _ df) fe (fun l i go => go (probe l i))
      (fun i j off go => go (join i j off)) e t (fun g => g)
  obtain ⟨x,ex,tx⟩ := cross
  obtain ⟨v,ev,xv⟩ := echo_project sym norm zero ke (probe k x)
  have g : CrossReading Q e f k e a v :=
    ⟨h.1,h.2.1,ev,t,x,ft,ta,fun i ei => (ex i ei).symm,fun i fi => (tx i fi).symm,xv⟩
  exact corner_name g am_refl am_refl (diag_unique r both de df (unit k a v ke g) h)

end

/-! ## RHSilenceInputs -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e f a b d i j k r t u v x z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Exact return on represented inputs recovers the reciprocal
    direction identity used in the geometric construction. -/
theorem silence_mutual (h : (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, (∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → (∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) →
      (CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b)) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) :
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, (∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v) := by
  obtain ⟨r,ee,project,join,cycle,f,orth,laws⟩ := h
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    (orth b).mp fb e (.inl am_refl) (sym _ _ eb)
  obtain ⟨⟨_,zero⟩,probe⟩ := corner_search sym norm ee fe project
  obtain ⟨d,de,df⟩ := silence_joint sym norm ee orth join
  obtain ⟨same,assoc⟩ := laws d de df
  have perp := silence_polar r zero ee probe orth df same assoc
  exact ⟨r,ee,project,join,cycle,f,perp,fun i ie if' =>
    ⟨silence_forward (laws i ie if').1,(laws i ie if').2⟩⟩

/-- No row-separation or second-unit assumption. This implication
    also works for the exceptional four-row model. -/
theorem silence_supply (h : (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, (∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) :
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, Q f f ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v) := by
  obtain ⟨r,ee,project,join,cycle,f,perp,laws⟩ := h
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨⟨_,zero⟩,probe⟩ := corner_search sym norm ee ((perp e).1.mp (.inl am_refl)) project
  obtain ⟨d,de,df⟩ := silence_joint sym norm ee (fun x => (perp x).2) join
  obtain ⟨unit,assoc⟩ := laws d de df
  exact ⟨r,ee,project,join,cycle,silence_frame r zero ee perp probe join de df unit assoc
    ((diag_products r ee).mpr cycle)⟩

end

/-! ## RHSilenceRecovery -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e f a b d i j k r t u v x z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Return to the same tests on the same relation, even when no
    solution has been constructed. -/
theorem silence_recover (h : (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, Q f f ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) :
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, (∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → (∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) →
      (CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b)) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v) := by
  obtain ⟨r,ee,project,join,cycle,f,ff,fe,both,laws⟩ := h
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨⟨_,zero⟩,probe⟩ := corner_search sym norm ee fe project
  have perp := silence_perp r zero ee ff fe probe both
  exact ⟨r,ee,project,join,cycle,f,fun x => (perp x).2,fun d de df =>
    ⟨silence_exact r zero ee fe probe join both de df (laws d de df).1,(laws d de df).2⟩⟩

end

/-! ## RHSilenceNeeded -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e f a b d k r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {A : X → X → Prop}

/-- The solution supplies all the new conditions at its first unit. -/
theorem silence_needed (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (¬ ∀ x y, Q x y → Q x x) ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, (∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → (∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) →
      (CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b)) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v) := by
  obtain ⟨r,ee,miss,tests⟩ := corner_needed s
  obtain ⟨_,_,rest⟩ := silence_recover ⟨r,ee,tests⟩
  exact ⟨r,ee,miss,rest⟩

end

/-! ## RHExactNeeded -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e f a b d i k l p r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A : X → X → Prop}

/-- The earlier conditions, before selection, already give the
    same composition law at every joint contact. -/
theorem exact_uniform (h : (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, (∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) :
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v → CrossReading Q e f d e z v := by
  obtain ⟨r,ee,project,join,_,f,perp,laws⟩ := h
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨⟨_,zero⟩,probe⟩ := corner_search sym p ee ((perp e).1.mp (.inl am_refl)) project
  obtain ⟨d,de,df⟩ := silence_joint sym p ee (fun x => (perp x).2) join
  obtain ⟨unit,assoc⟩ := laws d de df
  have both := silence_rows r zero ee probe perp de df unit assoc
  have rule := exact_reading r zero ee perp probe join both de df unit assoc
  intro g l quiet le lg k a b z u v ke az eu uv
  have fg := (perp g).2.mpr quiet
  have go {i x y w : X} (h : CrossReading Q e g i x y w) :=
    silence_replace sym p (sym _ _ lg) (local_incidence fg) (sym _ _ df) h
  have eu' := silence_transfer r ee perp probe de df unit le (go eu)
  exact exact_transfer r zero ee perp probe join both de df unit fg le lg
    (rule k a b z u v ke (go az) eu' (go uv))

/-- Recover all comparison conditions at the original unit. -/
theorem exact_needed (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    Q e e ∧ (∃ x y, ¬ Q x y) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v → CrossReading Q e f d e z v := by
  obtain ⟨r,ee,_,tests⟩ := silence_needed s
  have common := silence_mutual ⟨r,ee,tests⟩
  have uniform := exact_uniform common
  obtain ⟨_,_,project,_,cycle,_⟩ := common
  have cells := (exact_cells ee).mpr ⟨r,(diag_products r ee).mpr cycle,project⟩
  obtain ⟨_,_,_,sol⟩ := s
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  exact ⟨ee,⟨_,e,ra_origin w e⟩,cells,exact_equalize w,uniform⟩

end

/-! ## RHProbeNeeded -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e f a b d i j k l p r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A : X → X → Prop}

/-- The earlier global agreement condition implies the local test
    even at references which were not selected by the search. -/
theorem probe_local (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (equalize : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l)
    (ks : Q k s) : ∀ f i j r, (∀ b, Contact.A Q k b → ¬ Q f b) →
        (∀ b, Contact.A Q k b → ¬ Q i b) → ReturnedCell Q f i j →
        Q r k → Contact.Agree Q r i j := by
  intro f i j r quiet miss h _ a _
  rcases echo_cases sym p ks f with blank|⟨t,ft⟩
  · exact h.1 a (.inr (fun ⟨b,fb,_⟩ => blank b fb))
  have off := echo_off sym p ft quiet (.inl am_refl) (.inl am_refl) ft ks
  have fj := exact_axis sym ft h
  exact exact_two sym p equalize ft off h.1
    (fun b kb => ⟨fun ib => (miss b kb ib).elim,
      fun jb => (echo_quiet sym p ft quiet fj kb jb).elim⟩) a

/-- Extend the earlier composition rule to an equivalence. The
    initial reading supplies a representative for b, even at k=e. -/
theorem probe_uniform (h : (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, (∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) :
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  have rule := exact_uniform h
  obtain ⟨r,ee,project,join,_,f,perp,laws⟩ := h
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨⟨_,zero⟩,probe⟩ := corner_search sym p ee ((perp e).1.mp (.inl am_refl)) project
  obtain ⟨d,de,df⟩ := silence_joint sym p ee (fun x => (perp x).2) join
  obtain ⟨unit,assoc⟩ := laws d de df
  have both := silence_rows r zero ee probe perp de df unit assoc
  intro g l quiet le lg k a b z u v ke az eu
  refine ⟨rule g l quiet le lg k a b z u v ke az eu,?_⟩
  intro ev
  have fg := (perp g).2.mpr quiet
  have go {i x y w : X} (h : CrossReading Q e g i x y w) :=
    silence_replace sym p (sym _ _ lg) (local_incidence fg) (sym _ _ df) h
  have eg (s : X) (gs : Contact.A Q g s) (es : Q e s) :=
    echo_quiet sym p (sym _ _ lg) quiet gs (.inl am_refl) (sym _ _ es)
  obtain ⟨t,_,gt,tb,_⟩ := az.2.2.2
  have cross : ∃ x, Contact.Agree Q e u x ∧ Contact.Agree Q g t x :=
    echo_cross sym p zero ee (sym _ _ lg) eg (fun j i next => next (probe j i))
      (fun i j off next => next (join i j off)) u t (fun x => x)
  obtain ⟨x,ux,tx⟩ := cross
  obtain ⟨w,ew,xw⟩ := echo_project sym p zero ke (probe k x)
  have uw : CrossReading Q e g k u b w :=
    ⟨eu.2.2.1,az.2.1,ew,t,x,gt,tb,fun i ei => (ux i ei).symm,fun i gi => (tx i gi).symm,xw⟩
  have zw := rule g l quiet le lg k a b z u w ke az eu uw
  have wv := diag_unique r both de df
    (silence_transfer r ee perp probe de df unit le (go zw))
    (silence_transfer r ee perp probe de df unit le (go ev))
  exact corner_name uw am_refl am_refl wv

/-- All local tests are necessary at the same mark. -/
theorem probe_needed (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    Q e e ∧ (∃ x y, ¬ Q x y) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ f i j r, (∀ b, Contact.A Q k b → ¬ Q f b) →
        (∀ b, Contact.A Q k b → ¬ Q i b) → ReturnedCell Q f i j →
        Q r k → Contact.Agree Q r i j) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨r,ee,_,tests⟩ := silence_needed s
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨_,miss,cells,equalize,_⟩ := exact_needed s
  refine ⟨ee,miss,cells,?_,probe_uniform (silence_mutual ⟨r,ee,tests⟩)⟩
  intro x y
  obtain ⟨k,t,kt,xy,_⟩ := equalize x y
  exact ⟨k,t,kt,xy,probe_local sym p equalize kt⟩

end

/-! ## RHLiveInputs -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i k l p r s t u v x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A : X → X → Prop}

/-- Obtain the blank and one live silent reference before using
    composition. The reference is not required to be a unit. -/
theorem live_start (ee : Q e e) (miss : ¬ Q x y)
    (cells : ∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v)
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) :
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ hs_pair_order Q ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    ∃ o f s, Origin Q o ∧ Q f s ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
      (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) := by
  obtain ⟨r,comm,project⟩ := (exact_cells ee).mp cells
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨o,zero⟩ := probe_blank sym p ee project eq miss
  obtain ⟨f,s,fs,same⟩ := eq e o
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) := zero b ((same b fb).mp eb)
  exact ⟨r,comm,project,o,f,s,zero,fs,fe,(corner_search sym p ee fe project).2⟩

/-- The two-way law supplies the second direction, both required
    reading identities and constructive common contacts. -/
theorem live_supply (h : Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, (∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v) := by
  obtain ⟨ee,⟨x,y,xy,miss⟩,cells,eq,law⟩ := h
  have change (all : ∀ a b, Q a b → Q a a) := miss (all x y xy)
  obtain ⟨r,comm,project,o,f,s,zero,fs,fe,probe⟩ := live_start ee miss cells eq
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have quiet (b : X) (eb : Contact.A Q e b) (fb : Q f b) :=
    echo_quiet sym p ee fe eb (.inl am_refl) (sym _ _ fb)
  have test := live_test r zero ee probe change law eq
  have orth := probe_line sym p ee cells test fs quiet
  obtain ⟨d,de,df⟩ := live_joint sym p ee eq probe fs orth
  have unit (l : X) (le : Q l e) (lf : Q l f) := exact_unit zero fe (fun i => (orth i).mp)
    (fun k a b z u v ke az eu => (law f l quiet le lf k a b z u v ke az eu).mp)
  have both := silence_separate r zero ee probe orth df (unit d de df)
    (live_unique sym p zero ee fe (law f d quiet de df))
  exact ⟨r,ee,project,live_contacts r zero ee probe change law eq quiet de df both,(diag_products r ee).mp comm,
    f,silence_perp r zero ee fs fe probe both,
    fun l le lf => ⟨unit l le lf,fun a b z u v az eu =>
      (law f l quiet le lf l a b z u v le az eu).mpr⟩⟩

/-- Both motion outputs and preservation precede kernel selection. -/
theorem live_inputs (h : Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  obtain ⟨r,ee,tests⟩ := silence_supply (live_supply h)
  obtain ⟨x,y,xy,miss⟩ := h.2.1
  exact corner_inputs ⟨r,ee,fun all => miss (all x y xy),tests⟩

/-- Obtain all three tests back from a normalized solution. -/
theorem live_needed (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  have hit := (exact_supply (exact_needed s)).1
  obtain ⟨ee,_,cells,same,law⟩ := probe_needed s
  refine ⟨ee,hit,cells,?_,law⟩
  intro x y
  obtain ⟨k,t,kt,xy,_⟩ := same x y
  exact ⟨k,t,kt,xy⟩

end

/-! ## RHSampleInputs -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e f a b d i k s t u v w x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A : X → X → Prop}

/-- No use of the solution, frame or motion in the reconstruction
    of the old returned readings. -/
theorem sample_supply (h : Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨ee,⟨x,i,xi,miss⟩,read,gap,check,eq,law⟩ := h
  exact ⟨ee,⟨x,i,xi,miss⟩,(sample_return ee xi miss read gap check).1,eq,law⟩

/-- Construct the step, the perpendicular output and preservation
    of directional agreement at the same marks. -/
theorem sample_inputs (h : Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  live_inputs (sample_supply h)

/-- Recover the tests directly from the earlier characterization. -/
theorem sample_back (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨ee,miss,cells,eq,law⟩ := live_needed s
  obtain ⟨read,gap,check⟩ := sample_needed ee cells
  exact ⟨ee,miss,read,gap,check,eq,law⟩

end

/-! ## RHReportInputs -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i k s t u v w x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A : X → X → Prop}

/-- Supply the whole reading at every live direction before
    any motion is built. -/
theorem report_supply (h : Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨ee,miss,sym,point,resolve,gap,check,eq,law⟩ := h
  exact ⟨ee,miss,(report_iff sym gap resolve).mpr point,gap,check,eq,law⟩

/-- All three motion properties follow on the same marks. -/
theorem report_inputs (h : Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  sample_inputs (report_supply h)

/-- The solution recovers the conditions, including the actual
    blank answer in the case of silence. -/
theorem report_back (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨ee,⟨x,i,xi,miss⟩,read,gap,check,eq,law⟩ := sample_back s
  exact ⟨ee,⟨x,i,xi,miss⟩,sample_symmetric read,report_recognize read,
    report_resolve read gap xi miss,gap,check,eq,law⟩

end

/-! ## RHReachInputs -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k l s t u v w x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A : X → X → Prop}

/-- Dropping coverage is a direct weakening. -/
theorem reach_forget (common : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) :
    ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j := by
  intro k y t s kt ys off
  obtain ⟨a,ya,h⟩ := common k y t s kt ys off
  exact ⟨a,ya,h.2⟩

/-- The shortened criterion supplies the previous one before any
    use of the solution. -/
theorem reach_supply (h : Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨ee,bad,sym,point,resolve,gap,check,eq,law⟩ := h
  exact ⟨ee,bad,sym,point,resolve,reach_gap sym point resolve gap bad ee law eq,check,eq,law⟩

/-- All three motion conclusions now follow without a totality
    premise for any change of coordinates. -/
theorem reach_inputs (h : Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  report_inputs (reach_supply h)

theorem reach_necessary (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨ee,bad,sym,point,resolve,gap,check,eq,law⟩ := report_back s
  exact ⟨ee,bad,sym,point,resolve,reach_forget gap,check,eq,law⟩

end

/-! ## RHSingleShared -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {o a b c d i j k l m p q r s t u v w x y z : X}
variable {A : X → X → Prop}

/-- A path out of a live row ends at a live row. -/
theorem single_live (xu : ContactPath Q a k x u) (xi : Q x i) : ∃ t, Q u t := by
  rcases xu.2 with ⟨blank,_⟩|⟨_,_,_,_,_,t,_,_,_,_,ut⟩
  · exact (blank i xi).elim
  exact ⟨t,ut⟩

theorem single_path_dir (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (xi : Q x i) (uj : Q u j) (xu : Contact.A Q x u) :
    ∀ l, Contact.A Q l x ↔ Contact.A Q l u :=
  fun l => ⟨fun p => local_incidence ((flat x u i j xi uj xu l).mp (local_incidence p)),
    fun p => local_incidence ((flat x u i j xi uj xu l).mpr (local_incidence p))⟩

/-- When a single live input has two outputs, they give the same
    row. Use the same label twice. -/
theorem single_unique (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (keep : ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i)
    (xi : Q x i) (xu : ContactPath Q a k x u) (xv : ContactPath Q a k x v) :
    Contact.Row Q u v := by
  apply reach_stable sym resolve
  intro no
  have uv := (xv.1 u).mp ((xu.1 u).mpr (.inl am_refl))
  apply keep x u v i i xu xv _ ⟨i,.inl am_refl,.inl am_refl,xi⟩
  rintro ⟨j,_,_,uj,vj⟩
  exact no (ge_touch (frame_direction.mp uv) uj vj)

/-- If the first input meets the base, the second is only two
    contacts away. Both given outputs must agree with this route. -/
theorem single_near (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i) (keep : ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i)
    (ak : Contact.A Q a k) (kt : Q k t) (xi : Q x i) (zi : Q z i)
    (xu : ContactPath Q a k x u) (zv : ContactPath Q a k z v)
    (ax : ∃ d, Q a d ∧ Q x d) :
    ∃ j, Contact.A Q i j ∧ Q u j ∧ Q v j := by
  obtain ⟨d,ad,xd⟩ := ax
  obtain ⟨b,db,kb⟩ := reg _ _ _ _ ad kt ak
  obtain ⟨r,ar',br⟩ := reg _ _ _ _ (sym _ _ xd) (sym _ _ kb) db
  have rb := sym _ _ br
  have one : SharedContact Q a k x r := ⟨ar',d,b,ad,xd,db,kb,rb⟩
  have xr : ContactPath Q a k x r :=
    ⟨single_path_dir flat xi rb ar',.inr ⟨a,k,⟨ak,d,b,ad,ad,db,kb,kb⟩,one⟩⟩
  have ru := single_unique sym resolve keep xi xr xu
  obtain ⟨j,ij,rj⟩ := reg _ _ _ _ xi rb ar'
  obtain ⟨w,zw,jw⟩ := reg _ _ _ _ (sym _ _ zi) (sym _ _ rj) ij
  have wj := sym _ _ jw
  have path : ContactPath Q a k z w :=
    ⟨single_path_dir flat zi wj zw,.inr ⟨x,r,one,zw,i,j,xi,zi,ij,rj,wj⟩⟩
  have wv := single_unique sym resolve keep zi path zv
  exact ⟨j,ij,(ru j).mp rj,(wv j).mp wj⟩

/-- The two long routes can only arise for equal input rows.
    This eliminates failure of a common test without deciding
    whether the base has a common contact with either point. -/
theorem single_far (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i) (keep : ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i)
    (ak : Contact.A Q a k) (kt : Q k t) (xi : Q x i) (zi : Q z i)
    (xu : ContactPath Q a k x u) (zv : ContactPath Q a k z v) :
    ¬ ¬ ∃ j, Contact.A Q i j ∧ Q u j ∧ Q v j := by
  intro no
  have ax : Contact.A Q a x :=
    .inr (fun p => no (single_near sym resolve flat reg keep ak kt xi zi xu zv p))
  have az : Contact.A Q a z := by
    right
    intro p
    obtain ⟨j,ij,vj,uj⟩ := single_near sym resolve flat reg keep ak kt zi xi zv xu p
    exact no ⟨j,ij,uj,vj⟩
  have live : ∃ s, Q a s := by
    rcases xu.2 with ⟨blank,_⟩|⟨_,_,⟨_,s,_,hit,_⟩,_⟩
    · exact (blank i xi).elim
    exact ⟨s,hit⟩
  obtain ⟨s,as'⟩ := live
  have xz := (flat _ _ _ _ as' xi ax z).mp az
  have row := ge_touch (frame_direction.mp xz) xi zi
  have xv : ContactPath Q a k x v := by
    refine ⟨fun l => (single_path_dir flat xi zi xz l).trans (zv.1 l),?_⟩
    rcases zv.2 with ⟨blank,_⟩|⟨c,d,one,_,p,q,cp,zp,pq,dq,vq⟩
    · exact (blank i zi).elim
    exact .inr ⟨c,d,one,(zv.1 x).mp xz,p,q,cp,(row p).mpr zp,pq,dq,vq⟩
  apply keep x u v i i xu xv _ ⟨i,.inl am_refl,.inl am_refl,xi⟩
  rintro ⟨j,ij,_,uj,vj⟩
  exact no ⟨j,ij,uj,vj⟩

/-- Construct the test at u first. Any joint witness coincides
    with it. Decidability of a single contact finishes the proof. -/
theorem single_shared (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i) (keep : ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i)
    (ak : Contact.A Q a k) (kt : Q k t) (xi : Q x i) (zi : Q z i)
    (xu : ContactPath Q a k x u) (zv : ContactPath Q a k z v) :
    ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j := by
  obtain ⟨m,um⟩ := single_live xu xi
  obtain ⟨j,ij,uj⟩ := reg _ _ _ _ xi um ((xu.1 x).mp (.inl am_refl))
  have rel := single_path_dir flat (sym _ _ xi) (sym _ _ uj) ij
  refine ⟨j,fun l => (rel l).mp,uj,?_⟩
  rcases reach_contact sym resolve j v with vj|no
  · exact vj
  exfalso
  apply single_far sym resolve flat reg keep ak kt xi zi xu zv
  rintro ⟨p,ip,up,vp⟩
  have jp := (flat _ _ _ _ (sym _ _ xi) (sym _ _ uj) ij p).mp ip
  have row := ge_touch (frame_direction.mp jp) (sym _ _ uj) (sym _ _ up)
  exact no ((rw_column sym row).mpr vp)

end

/-! ## RHSingleTransport -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c i j k l m p r s t u v x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- A single occupied test lets us recover membership of a direction
    from its double negation by deciding contact at that test. -/
theorem single_stable (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (sj : Q s j)
    (nn : ¬ ¬ Contact.A Q l s) : Contact.A Q l s := by
  rcases reach_contact sym resolve j l with lj|no
  · left
    apply reach_stable sym resolve
    intro neq
    exact nn (fun a => a.elim neq (fun off => off ⟨j,lj,sj⟩))
  right
  intro together
  exact nn (fun a => a.elim (fun row => no ((row j).mp sj)) (fun off => off together))

/-- With the two direction labels fixed, silence pulls back twice.
    Neither transfer produces a witness by double-negation elimination. -/
theorem single_pull (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i)
    (same : ∀ i, Contact.A Q i x ↔ Contact.A Q i y) (xt : Q x t) (ys : Q y s)
    (lt : Contact.A Q l t) (mt : Contact.A Q m t) :
    ¬ ¬ ∃ r, Contact.A Q l r ∧ Contact.A Q m r ∧ Q y r := by
  intro none
  rcases (same x).mp (.inl am_refl) with row|off
  · exact none ⟨t,lt,mt,(row t).mpr xt⟩
  obtain ⟨a,xa,keep⟩ := gap y x s t ys xt (fun ⟨j,yj,xj⟩ => off ⟨j,xj,yj⟩)
  have dir (i : X) := (xa.1 i).symm.trans (same i)
  have ay : ContactPath Q a y a y := by
    rcases xa.2 with ⟨zero,_⟩|⟨z,b,⟨_,u,v,au,_,uv,yv,_⟩,_⟩
    · exact (zero t xt).elim
    have one : SharedContact Q a y a y :=
      ⟨(dir a).mp (.inl am_refl),u,v,au,au,uv,yv,yv⟩
    exact ⟨dir,.inr ⟨a,y,one,one⟩⟩
  apply keep x a a l m xa xa _ ⟨t,lt,mt,xt⟩
  rintro ⟨j,lj,mj,aj,_⟩
  apply keep a y y l m ay ay _ ⟨j,lj,mj,aj⟩
  rintro ⟨r,lr,mr,yr,_⟩
  exact none ⟨r,lr,mr,yr⟩

/-- One fixed label is the test at the destination. Any hit on
    that direction must be that test up to row equality. -/
theorem single_test (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i)
    (same : ∀ i, Contact.A Q i x ↔ Contact.A Q i y) (xt : Q x t) (ys : Q y s)
    (ts : Contact.A Q t s) (lt : Contact.A Q l t) : Contact.A Q l s := by
  apply single_stable sym resolve (sym _ _ ys)
  intro miss
  apply single_pull gap same xt ys lt (local_incidence ts)
  rintro ⟨r,lr,sr,yr⟩
  have rs := ge_touch (frame_direction.mp sr) (sym _ _ ys) (sym _ _ yr)
  exact miss (frame_direction.mpr (am_along (frame_direction.mp lr) (am_rev rs)))

theorem single_tests (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i)
    (same : ∀ i, Contact.A Q i x ↔ Contact.A Q i y) (xt : Q x t) (ys : Q y s)
    (ts : Contact.A Q t s) : ∀ i, Contact.A Q i t ↔ Contact.A Q i s :=
  fun _ => ⟨single_test sym resolve gap same xt ys ts,
    single_test sym resolve gap (fun i => (same i).symm) ys xt (local_incidence ts)⟩

/-- Read a shared comparison backwards through both of its tests. -/
theorem single_reverse (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i)
    (same : ∀ i, Contact.A Q i x ↔ Contact.A Q i y)
    (share : SharedContact Q e f x y) (ef : Contact.A Q e f) :
    ∀ i, Contact.A Q i e ↔ Contact.A Q i f := by
  obtain ⟨_,t,s,et,xt,ts,fs,ys⟩ := share
  exact single_tests sym resolve gap (single_tests sym resolve gap same xt ys ts) (sym _ _ et) (sym _ _ fs) ef

/-- A single specified output across disjoint live rows suffices.
    No second step or coverage on arbitrary inputs is assumed. -/
theorem single_same (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i) (xt : Q x t) (ys : Q y s)
    (xy : Contact.A Q x y) : ∀ i, Contact.A Q i x ↔ Contact.A Q i y := by
  rcases xy with row|off
  · exact fun i => ⟨fun p => frame_direction.mpr
      (am_along (frame_direction.mp p) (am_rev row)),fun p => frame_direction.mpr
      (am_along (frame_direction.mp p) row)⟩
  obtain ⟨a,ya,_⟩ := gap x y t s xt ys off
  have ax := local_incidence ((ya.1 x).mp (.inr off))
  rcases ya.2 with ⟨blank,_⟩|⟨b,c,l,r⟩
  · exact (blank s ys).elim
  have bc := single_reverse sym resolve gap ya.1 r l.1
  have endpt := single_reverse sym resolve gap bc l ax
  exact fun i => ((ya.1 i).trans (endpt i)).symm

theorem single_flat (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i) :
    ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j := by
  intro x y t s xt ys xy i
  have p := single_same sym resolve gap xt ys xy i
  exact ⟨fun a => local_incidence (p.mp (local_incidence a)),
    fun a => local_incidence (p.mpr (local_incidence a))⟩

/-- Once intersecting directions agree, resolve one actual reading.
    The negative alternative contradicts the pullback of silence. -/
theorem single_transfer (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i) :
    ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i := by
  intro x y t s xt ys xy
  rcases resolve t y with hit|⟨o,z,h⟩
  · exact hit
  exfalso
  apply single_pull gap (single_same sym resolve gap xt ys xy) xt ys
    (l:=t) (m:=t) (.inl am_refl) (.inl am_refl)
  rintro ⟨i,ti,_,yi⟩
  exact z i ((h i ti).mp yi)

end

/-! ## RHPivotColumns -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {o a d i j k l m r s t u v x y : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Retain the directions of just one occupied column. No path or
    motion occurs in this test. Equal rows already have the same hits. -/
theorem pivot_column (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r)
    (xt : Q x t) (ys : Q y s) (xy : Contact.A Q x y) :
    ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r := by
  rcases xy with row|off
  · exact ⟨t,(row t).mpr xt,fun _ h => h⟩
  exact carry x y t s xt ys off

theorem pivot_transfer (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) :
    ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i := by
  intro x y t s xt ys xy
  obtain ⟨r,yr,send⟩ := pivot_column carry xt ys xy
  exact ⟨r,send t (.inl am_refl),yr⟩

/-- The first transfer gives a column at y. Apply the test to the
    two columns in reverse incidence. The new hit must have y's row. -/
theorem pivot_direction (sym : ∀ x y, Q x y → Q y x)
    (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r)
    (xt : Q x t) (ys : Q y s) (xy : Contact.A Q x y)
    (lx : Contact.A Q l x) : Contact.A Q l y := by
  obtain ⟨r,tr,yr⟩ := pivot_transfer carry x y t s xt ys xy
  obtain ⟨v,rv,send⟩ := pivot_column carry (sym _ _ xt) (sym _ _ yr) tr
  have yv := send y (local_incidence xy)
  have row := ge_touch (frame_direction.mp yv) yr (sym _ _ rv)
  exact frame_direction.mpr (am_along (frame_direction.mp (send l lx)) (am_rev row))

theorem pivot_flat (sym : ∀ x y, Q x y → Q y x)
    (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) :
    ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j := by
  intro x y t s xt ys xy j
  exact ⟨fun h => local_incidence (pivot_direction sym carry xt ys xy (local_incidence h)),
    fun h => local_incidence (pivot_direction sym carry ys xt (local_incidence xy) (local_incidence h))⟩

/-- The previous condition already implies the static test. -/
theorem pivot_carry (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i) :
    ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r := by
  intro x y t s xt ys off
  obtain ⟨r,tr,yr⟩ := single_transfer sym resolve gap _ _ _ _ xt ys (.inr off)
  have d := single_path_dir (single_flat sym resolve gap) (sym _ _ xt) (sym _ _ yr) tr
  exact ⟨r,yr,fun l => (d l).mp⟩

end

/-! ## RHPivotUnit -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e o a b i j k l m r s t u v x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- The previous rule already rules out different output rows
    for these paths, including for a blank input. -/
theorem pivot_restrict (sym : ∀ x y, Q x y → Q y x)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i) (ee : Q e e) :
    ∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a ∧
      ∀ x u v, ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v := by
  intro y s ys off
  obtain ⟨a,ya,keep⟩ := gap e y e s ee ys off
  refine ⟨a,ya,?_⟩
  intro x u v xu xv
  rcases reach_cases point resolve x with z|⟨i,xi⟩
  · exact fun t => ⟨fun h => (inward_blank xu z t h).elim,fun h => (inward_blank xv z t h).elim⟩
  exact single_unique sym resolve keep xi xu xv

/-- Recover the one-input test for a path with a unique output row. -/
theorem pivot_keep (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r)
    (unique : ∀ x u v, ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v) :
    ∀ x u v l m, ContactPath Q a e x u → ContactPath Q a e x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i := by
  rintro x u v l m xu xv silent ⟨i,li,mi,xi⟩
  obtain ⟨s,us⟩ := single_live xu xi
  obtain ⟨j,uj,send⟩ := pivot_column carry xi us ((xu.1 x).mp (.inl am_refl))
  exact silent ⟨j,send l li,send m mi,uj,(unique x u v xu xv j).mp uj⟩

/-- For every live member of the unit direction one comparison
    repeated twice takes it to the unit up to equality of rows. -/
theorem pivot_unit (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r)
    (step : ∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a ∧
      ∀ x u v, ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e) :
    ∀ y s, Contact.A Q e y → Q y s →
      ∃ a u v, KeepsShared Q a e ∧ ContactPath Q a e y u ∧ ContactPath Q a e u v ∧ Contact.Row Q v e := by
  intro y s ey ys
  rcases ey with same|off
  · have id (x : X) : ContactPath Q e e x x := by
      obtain ⟨_,path⟩ := cover _ _ _ _ ee ee (.inl am_refl) x
      exact incidence_lift (repeat_paired.mpr (sc_refl Q)) rfl rfl path
    exact ⟨e,y,y,sample_identity sym id,id y,id y,same⟩
  obtain ⟨a,ya,unique⟩ := step y s ys off
  obtain ⟨t,at'⟩ := single_live ya ys
  have ae := local_incidence ((ya.1 e).mp (.inr off))
  have keep : KeepsShared Q a e :=
    ⟨cover _ _ _ _ at' ee ae,fun _ _ _ _ _ => single_shared sym resolve
      (pivot_flat sym carry) (pivot_transfer carry) (pivot_keep carry unique) ae ee⟩
  exact ⟨a,a,e,keep,ya,normalize_second sym keep ya ae ys,am_refl⟩

end

/-! ## RHPivotSpread -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d i j k l m p r s t u v w x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Move a two-step return across a single shared contact. The
    same comparison can be used at the new point. -/
theorem pivot_edge (sym : ∀ x y, Q x y → Q y x)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (atR : ∀ y s, Contact.A Q r y → Q y s →
      ∃ a u v, KeepsShared Q a e ∧ ContactPath Q a e y u ∧ ContactPath Q a e u v ∧ Contact.Row Q v r)
    (ri : Q r i) (ki : Q k i) :
    ∀ y s, Contact.A Q k y → Q y s →
      ∃ a u v, KeepsShared Q a e ∧ ContactPath Q a e y u ∧ ContactPath Q a e u v ∧ Contact.Row Q v k := by
  intro y s ky ys
  obtain ⟨p,d,⟨rp,t,j,kt,rt,tj,yj,pj⟩,pd⟩ := reach_extend sym reg ky ys ki ri
  obtain ⟨a,u,v,h,pu,uv,vr⟩ := atR p d rp pd
  obtain ⟨b,yb⟩ := h.1 y
  obtain ⟨w,bw⟩ := h.1 b
  have m := shared_send sym h
  have edge : SharedContact Q p r y k :=
    ⟨local_incidence ky,j,t,pj,yj,local_incidence tj,rt,kt⟩
  exact ⟨a,b,w,h,yb,bw,normalize_pin sym (inward_chain m m) ⟨u,pu,uv⟩ vr ⟨b,yb,bw⟩ edge⟩

/-- The return at e now works at every live reference. -/
theorem pivot_spread (sym : ∀ x y, Q x y → Q y x)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (span : ∀ a i x t, Q a i → Q x t → ∃ z j l, Q a j ∧ Q z j ∧ Q z l ∧ Q x l)
    (unit : ∀ y s, Contact.A Q e y → Q y s →
      ∃ a u v, KeepsShared Q a e ∧ ContactPath Q a e y u ∧ ContactPath Q a e u v ∧ Contact.Row Q v e)
    (ee : Q e e) (kt : Q k t) :
    ∀ y s, Contact.A Q k y → Q y s →
      ∃ a u v, KeepsShared Q a e ∧ ContactPath Q a e y u ∧ ContactPath Q a e u v ∧ Contact.Row Q v k := by
  obtain ⟨z,i,j,ei,zi,zj,kj⟩ := span _ _ _ _ ee kt
  exact pivot_edge sym reg (pivot_edge sym reg unit ei zi) zj kj

/-- Use the middle point as the starting reference. The old test
    for two inputs is obtained at every ordered disjoint pair. -/
theorem pivot_gap (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r)
    (step : ∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a ∧
      ∀ x u v, ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v)
    (span : ∀ a i x t, Q a i → Q x t → ∃ z j l, Q a j ∧ Q z j ∧ Q z l ∧ Q x l)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e) :
    ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j := by
  intro k y t s kt ys off
  have unit := pivot_unit sym resolve carry step cover ee
  obtain ⟨a,u,v,h,yu,uv,vk⟩ := pivot_spread sym (pivot_transfer carry) span unit ee kt y s (.inr off) ys
  obtain ⟨i,ui⟩ := single_live yu ys
  have id (x : X) : ContactPath Q u u x x := by
    obtain ⟨_,path⟩ := cover _ _ _ _ ui ui (.inl am_refl) x
    exact incidence_lift (repeat_paired.mpr (sc_refl Q)) rfl rfl path
  have change := normalize_rebase sym id h uv
  refine ⟨u,echo_name vk ((change y u).mpr yu),?_⟩
  intro x z j b c xj zj xb zc
  exact h.2 x z j b c xj zj ((change x b).mp (echo_name (am_rev vk) xb))
    ((change z c).mp (echo_name (am_rev vk) zc))

end

/-! ## RHRereadReading -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e a i j k l m p q r s t u v x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

theorem reread_reciprocal (sym : ∀ x y, Q x y → Q y x)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i) :
    ∀ k x i, Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t := by
  intro k x i xi quiet t xt kt
  obtain ⟨s,ks,xs⟩ := reg _ _ _ _ (sym _ _ kt) xi (local_incidence xt)
  exact quiet s ks xs

theorem reread_agree (sym : ∀ x y, Q x y → Q y x)
    (orbit : ∀ k x t s, Q k t → Q x s → Contact.A Q k x →
      ∃ H G, Contact.Paired Q H G ∧ H k x) :
    ∀ k t x y, Q k t → (Contact.Match Q k x k y ↔ Contact.Agree Q k x y) := by
  intro k t x y kt
  constructor
  · intro m i ki
    constructor
    · intro xi
      obtain ⟨_,_,q,h⟩ := orbit k i t x kt (sym _ _ xi) ki
      exact sym _ _ ((m _ _ q i i h h).mp (sym _ _ xi))
    intro yi
    obtain ⟨_,_,q,h⟩ := orbit k i t y kt (sym _ _ yi) ki
    exact sym _ _ ((m _ _ q i i h h).mpr (sym _ _ yi))
  intro eq H G p i j ki kj
  have a := (p.1.2.2 ki k).mp (.inl am_refl)
  have row := sc_row (repeat_paired.mp p) ki kj y
  exact Iff.trans ⟨fun ix => sym _ _ ((eq i a).mp (sym _ _ ix)),
    fun iy => sym _ _ ((eq i a).mpr (sym _ _ iy))⟩ row

theorem reread_blank (sym : ∀ x y, Q x y → Q y x)
    (orbit : ∀ k x t s, Q k t → Q x s → Contact.A Q k x →
      ∃ H G, Contact.Paired Q H G ∧ H k x) :
    ∀ k t x a, Q k t → RawRead Q e k x a →
      (Origin Q a ↔ ∀ i, Contact.A Q k i → ¬ Q x i) := by
  intro k t x a kt r
  constructor
  · intro z i ki xi
    obtain ⟨H,G,p,h⟩ := orbit k i t x kt (sym _ _ xi) ki
    obtain ⟨j,ej⟩ := p.1.1 e
    exact z j (sym _ _ ((r.2.1 H G p i j h ej).mp (sym _ _ xi)))
  intro no
  rcases r.2.2 with z|⟨_,_,i,p,h,ix⟩
  · exact z
  exact (no i ((p.1.2.2 h k).mp (.inl am_refl)) (sym _ _ ix)).elim

/-- The local reciprocity test is equivalent to exact recovery of (5)
    in every live direction, and to coverage by paired comparisons. -/
theorem reread_directions (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) :
    ((∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ↔ (∀ k t x y, Q k t → (Contact.Agree Q k x y ↔
      ∀ a, RawRead Q e k x a ↔ RawRead Q e k y a))) ∧
    ((∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ↔ (∀ k x t s, Q k t → Q x s → Contact.A Q k x →
      ∃ H G, Contact.Paired Q H G ∧ H k x)) ∧
    ((∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ↔ (∀ k x i, Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)) := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  have rev := fun h => reread_reciprocal sym (pivot_transfer (reread_columns h))
  have localize := fun h k x i (_ : Q e k) (xi : Q x i) =>
    (show ∀ k x i, Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t from h) k x i xi
  refine ⟨⟨?_,?_⟩,⟨reread_orbit cells,fun h => localize (rev h)⟩,
    ⟨fun q => rev (reread_orbit cells q),localize⟩⟩
  · intro quiet k t x y kt
    exact (reread_agree sym (reread_orbit cells quiet) k t x y kt).symm.trans (reread_equal cells)
  intro rule k x i ek xi no t xt kt
  obtain ⟨a,r⟩ := ((raw_whole sym ee).mp whole).2 k x
  have z : Origin Q a := by
    rcases r.2.2 with z|⟨_,_,j,p,h,jx⟩
    · exact z
    exact (no j ((p.1.2.2 h k).mp (.inl am_refl)) (sym _ _ jx)).elim
  have eq : Contact.Match Q x k x a := by
    intro H G p u v xu _
    refine ⟨?_,fun va => (z v (sym _ _ va)).elim⟩
    intro uk
    obtain ⟨l,lk⟩ := p.2.1.2.1 k
    exact (no l ((p.2.1.2.2 lk k).mpr (.inl am_refl)) ((p.2.2 xu lk).mpr uk)).elim
  exact z t (((rule x i k a xi).mpr ((reread_equal cells).mp eq) t xt).mp kt)

end

/-! ## RHFinishMatch -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e f a b d i j k p q s t u v x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Every first-axis value reports itself at a reference meeting e. -/
theorem finish_name (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a)
    (ke : Q k e) (ea : Contact.A Q e a) : RawRead Q e k a a := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  have run := ((raw_whole sym ee).mp whole).1
  rcases contact_reach sym ee run (frame_direction.mp ea) with z|⟨_,_,p,h⟩
  · exact reread_null sym z z
  exact reread_value sym ee run ((raw_contact sym ee whole k e).mp ke) (repeat_paired.mpr p) h h

/-- Geometric and cell descriptions of the very same report. -/
theorem finish_tag (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a)
    (quiet : ∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) :
    ∀ k x a, Q k e → (RawRead Q e k x a ↔
      Contact.A Q e a ∧ Contact.Agree Q k x a) := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  have run := ((raw_whole sym ee).mp whole).1
  intro k x a ke
  have same := reread_agree sym (reread_orbit cells quiet) k e x a ke
  exact ⟨fun h => ⟨h.1,same.mp (raw_chain h.2.1 (raw_flip (finish_name cells ke h.1).2.1))⟩,
    fun h => raw_of_match sym ee run h.1 (raw_chain (same.mpr h.2) (finish_name cells ke h.1).2.1)⟩

/-- Put the same first-axis input on both sides. Only the
    identity comparison on the outputs is needed for visibility. -/
theorem finish_weak (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a)
    (tag : ∀ k x a, Q k e → (RawRead Q e k x a ↔
      Contact.A Q e a ∧ Contact.Agree Q k x a))
    (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q) :
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a u y, Q k e → CrossReading Q e f d e a u → Contact.Agree Q e y u →
      (∀ b, Contact.A Q f b → ¬ Q y b) → (Q k y ↔ Q e u) := by
  obtain ⟨_,ee,whole⟩ := self_return_iff.mp cells
  rintro f d quiet de df k a u y ke ⟨_,ea,eu,t,p,ft,ta,pe,pt,pu⟩ yu silent
  have af : Contact.Agree Q f a y := fun i fi =>
    ⟨fun ai => (reach_quiet sym flat reg (sym _ _ df) quiet fi ea (sym _ _ ai)).elim,
      fun yi => (silent i fi yi).elim⟩
  have hit := (pe e (.inl am_refl)).mpr ee
  have dt := ((tag d t a de).mpr ⟨ea,ta⟩).2.1
  have dp := (tag d p u de).mpr ⟨eu,pu⟩
  have dy := raw_chain dp.2.1 (raw_flip ((tag e y u ee).mpr ⟨eu,yu⟩).2.1)
  have ds := raw_chain dt (raw_flip (finish_name cells ke ea).2.1)
  have out := law f d quiet de df k a y p p t t ke hit hit ft ft af pt pt dt dy ds
  exact raw_chain out dp.2.1 Eq Eq (repeat_paired.mpr (sc_refl Q)) k e rfl rfl

end

/-! ## RHRereadPoint -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a i j k p q r s t u v x y z : X}
variable {h : X}
variable {A B H G : X → X → Prop}

/-- In the blank case the reported name supplies exactly the blank
    needed to read the point fixed-point equation. -/
theorem reread_cases (sym : ∀ x y, Q x y → Q y x)
    (total : ∀ x y, ∃ a, RawRead Q e x y a) (blank : ∀ k t x a, Q k t → RawRead Q e k x a →
      (Origin Q a ↔ ∀ i, Contact.A Q k i → ¬ Q x i))
    (fixed : ∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) :
    ∀ x, Origin Q x ∨ ∃ i, Q x i := by
  intro x
  obtain ⟨a,r⟩ := total x x
  rcases r.2.2 with z|⟨_,_,i,p,h,ix⟩
  · exact .inl (fun t xt => report_silent ((step_fixed z).mp fixed) z
      ((blank x t x a xt r).mp z) t xt)
  exact .inr ⟨i,sym _ _ ix⟩

theorem reread_resolve (sym : ∀ x y, Q x y → Q y x)
    (total : ∀ x y, ∃ a, RawRead Q e x y a) (blank : ∀ k t x a, Q k t → RawRead Q e k x a →
      (Origin Q a ↔ ∀ i, Contact.A Q k i → ¬ Q x i))
    (cases : ∀ x, Origin Q x ∨ ∃ i, Q x i) :
    ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o := by
  intro k x
  rcases cases k with zk|⟨t,kt⟩
  · rcases cases x with zx|⟨s,xs⟩
    · exact .inr ⟨x,zx,fun _ _ => Iff.rfl⟩
    exact .inl ⟨s,.inr (fun ⟨j,kj,_⟩ => zk j kj),xs⟩
  obtain ⟨a,r⟩ := total k x
  rcases r.2.2 with z|⟨_,_,i,p,h,ix⟩
  · have no := (blank k t x a kt r).mp z
    exact .inr ⟨a,z,fun i ki => ⟨fun xi => (no i ki xi).elim,fun ai => (z i ai).elim⟩⟩
  exact .inl ⟨i,(p.1.2.2 h k).mp (.inl am_refl),sym _ _ ix⟩

theorem reread_definite (sym : ∀ x y, Q x y → Q y x)
    (blank : ∀ k t x a, Q k t → RawRead Q e k x a →
      (Origin Q a ↔ ∀ i, Contact.A Q k i → ¬ Q x i))
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) :
    ∀ x a, RawRead Q e x x a → (Origin Q a ↔ Origin Q x) := by
  intro x a r
  refine ⟨fun z t xt => report_silent point z ((blank x t x a xt r).mp z) t xt,?_⟩
  intro zx
  rcases r.2.2 with z|⟨_,_,i,_,_,ix⟩
  · exact z
  exact (zx i (sym _ _ ix)).elim

/-- The reverse implication needs only total readings and symmetry. -/
theorem reread_recognize (sym : ∀ x y, Q x y → Q y x)
    (total : ∀ x y, ∃ a, RawRead Q e x y a) (diag : ∀ x a, RawRead Q e x x a → (Origin Q a ↔ Origin Q x)) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  intro k x
  refine ⟨fun r => ⟨.inl r,fun i _ => r i⟩,?_⟩
  rintro ⟨kx,eq⟩
  obtain ⟨a,h⟩ := total k k
  rcases h.2.2 with za|⟨_,_,i,p,ki,ik⟩
  · have zk := (diag k a h).mp za
    exact fun i => eq i (.inr (fun ⟨t,kt,_⟩ => zk t kt))
  have ai := (p.1.2.2 ki k).mp (.inl am_refl)
  have hit := sym _ _ ik
  exact am_rev (ge_touch (frame_direction.mp kx) hit ((eq i ai).mpr hit))

/-- Point return, point recognition and anisotropy are equivalent
    under cell return and local reciprocity. -/
theorem reread_point (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) (quiet : ∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) :
    ((∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ↔ (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)) ∧
    ((∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ↔ (∀ x a, RawRead Q e x x a → (Origin Q a ↔ Origin Q x))) := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  have orbit := reread_orbit cells quiet
  have total := ((raw_whole sym ee).mp whole).2
  have blank := reread_blank (e:=e) sym orbit
  refine ⟨⟨?_,cancel_fixed⟩,⟨reread_definite sym blank,reread_recognize sym total⟩⟩
  intro fixed
  have r := reread_resolve sym total blank (reread_cases sym total blank fixed)
  exact (report_fixed r).mp fixed

/-- Square roots at every live reference. No assumption on
    commutativity or on how two directional readings compose. -/
theorem reread_axis (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) (quiet : ∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)
    (fixed : ∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) :
    ∀ k t x, Q k t → (Contact.A Q k x ↔ Origin Q x ∨
      ∃ H G u, Contact.Paired Q H G ∧ H k u ∧ H u x) := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  have orbit := reread_orbit cells quiet
  have total := ((raw_whole sym ee).mp whole).2
  intro k t x kt
  constructor
  · intro kx
    rcases reread_cases sym total (reread_blank sym orbit) fixed x with zx|⟨s,xs⟩
    · exact .inl zx
    obtain ⟨_,_,p,h⟩ := orbit k x t s kt xs kx
    obtain ⟨A,B,q,first,_⟩ := reread_square cells _ _ p
    obtain ⟨u,ku,ux⟩ := first k x h
    exact .inr ⟨A,B,u,q,ku,ux⟩
  rintro (z|⟨_,_,_,q,ku,ux⟩)
  · exact .inr (fun ⟨j,_,xj⟩ => z j xj)
  exact (q.1.2.2 ux k).mp ((q.1.2.2 ku k).mp (.inl am_refl))

end

/-! ## RHSingleUnit -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k l n p s t u v w x y z : X}
variable {A : X → X → Prop}

/-- Evaluating the exchange test on identity paths already forces
    contact at the mark. This works even if the mark was blank. -/
theorem single_unit (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (check : ∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) : Q e e := by
  have p : ContactPath Q e e e e := by
    refine ⟨fun _ => Iff.rfl,?_⟩
    rcases reach_cases point resolve e with z|⟨t,et⟩
    · exact .inl ⟨z,z⟩
    have id : SharedContact Q e e e e := ⟨.inl am_refl,t,t,et,et,.inl am_refl,et,et⟩
    exact .inr ⟨e,e,id,id⟩
  exact check e e e e e e p p p p p p

/-- A common reading of two disjoint live rows can only be blank. -/
theorem single_blank (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) :
    ∃ o, Origin Q o := by
  obtain ⟨x,y,_,_,_,_,off⟩ := split
  obtain ⟨k,_,_,same⟩ := eq x y
  rcases resolve k x with ⟨s,ks,xs⟩|⟨o,z,_⟩
  · exact (off ⟨s,xs,(same s ks).mp xs⟩).elim
  exact ⟨o,z⟩

/-- A single pair of disjoint live rows excludes a singleton
    direction anywhere in the table, by contact transfer. -/
theorem single_rich (sym : ∀ x y, Q x y → Q y x)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (thin : ∀ b j, Contact.A Q a b → Q b j → Contact.Row Q b a) : False := by
  obtain ⟨x,v,j,l,xj,vl,off⟩ := split
  have nope (only : ∀ b n, Contact.A Q x b → Q b n → Contact.Row Q b x) : False :=
    off ⟨j,xj,(only v l (.inr off) vl j).mpr xj⟩
  have ax : Contact.A Q a x := by
    right
    rintro ⟨t,at',xt⟩
    exact nope (reach_thin sym reg (reach_thin sym reg thin at') (sym _ _ xt))
  have xa := thin _ _ ax xj
  exact nope (fun b l xb bl => am_trans (thin b l
    (local_incidence (frame_direction.mpr (am_along (frame_direction.mp (local_incidence xb)) xa))) bl)
    (am_rev xa))

/-- A strict row extension of the unit would give a singleton direction. -/
theorem single_pin (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (ee : Q e e)
    (xe : Q x e) (keep : ∀ k, Q k e → Q k x) : Contact.Row Q x e := by
  apply reach_stable sym resolve
  intro no
  apply single_rich (a:=x) sym reg split
  intro b j xb bj
  rcases xb with same|off
  · exact same
  have eb : Contact.A Q e b := .inr (fun ⟨t,et,bt⟩ =>
    off ⟨t,sym _ _ (keep t (sym _ _ et)),bt⟩)
  have ex := (flat _ _ _ _ ee bj eb x).mpr (local_incidence (.inr off))
  exact (no (am_rev (ge_touch (frame_direction.mp ex) ee xe))).elim

/-- A silent reading at f and a contact with e force the entire
    row of e. Use both orders only at the blank input. -/
theorem single_fix (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (fs : Q f s) (xe : Q x e)
    (silent : ∀ b, Contact.A Q f b → ¬ Q x b) : Contact.Row Q x e := by
  apply single_pin sym flat reg split resolve ee xe
  intro k ke
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    reach_quiet sym flat reg fs quiet fb (.inl am_refl) (sym _ _ eb)
  have blank (i : X) : Contact.A Q i o := .inr (fun ⟨j,_,oj⟩ => zero j oj)
  obtain ⟨v,ev,xv⟩ := reach_project sym flat reg resolve ke x
  have read : CrossReading Q e f k e o v :=
    ⟨.inl am_refl,blank e,ev,o,x,blank f,fun _ _ => Iff.rfl,
      reach_read sym flat ee (.inl am_refl) xe ee,
      fun i fi => ⟨fun xi => (silent i fi xi).elim,fun oi => (zero i oi).elim⟩,xv⟩
  have ve : Contact.Row Q v e := by
    apply reach_stable sym resolve
    intro no
    apply reach_off sym flat reg target ee fe (.inl am_refl) (.inl am_refl) ee fs
    right
    rintro ⟨d,ed,fd⟩
    have rule := law f d quiet (sym _ _ ed) (sym _ _ fd)
    have empty : CrossReading Q e f k o o o :=
      ⟨blank e,blank e,blank e,o,o,blank f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
        fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
    have one : CrossReading Q e f d e o e := corner_one zero fe
    exact no (reach_unique sym flat reg target zero ee fe rule o v e
      ((rule k o o o e v ke empty one).mp read) one)
  exact sym _ _ ((xv k (.inl am_refl)).mpr ((ve k).mpr (sym _ _ ke)))

/-- Equalize d with the blank. Its silent reference must see the
    unit, otherwise d is the unit but also meets a silent point.
    The resulting witness is the only inverse needed here. -/
theorem single_inverse (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (de : Q d e) (df : Q d f) :
    ∃ n, CrossReading Q e f d e n o := by
  obtain ⟨k,t,kt,same⟩ := eq d o
  have silent (b : X) (kb : Contact.A Q k b) (db : Q d b) := zero b ((same b kb).mp db)
  rcases resolve e k with ⟨i,ei,ki⟩|⟨a,z,ka⟩
  · obtain ⟨x,kx,ex⟩ := reg _ _ _ _ (sym _ _ ki) ee (local_incidence ei)
    have xo : Contact.Agree Q d x o := fun b db =>
      ⟨fun xb => (reach_quiet sym flat reg de silent db kx (sym _ _ xb)).elim,fun ob => (zero b ob).elim⟩
    obtain ⟨u,fu,xu⟩ := reach_self sym flat reg resolve target (sym _ _ df) x
    obtain ⟨n,en,un⟩ := reach_project sym flat reg resolve de u
    exact ⟨n,.inl am_refl,en,.inr (fun ⟨j,_,oj⟩ => zero j oj),u,x,fu,un,
        reach_read sym flat ee (.inl am_refl) (sym _ _ ex) ee,xu,xo⟩
  have row := single_fix sym flat reg target split resolve zero ee law
    (fun b eb kb => z b ((ka b eb).mp kb)) kt de silent
  exact (quiet e (.inl am_refl) (sym _ _ ((row f).mp df))).elim

end

/-! ## RHFinishSilent -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k n s t u v x y z : X}
variable {A : X → X → Prop}

/-- Only compare two completed evaluations. Specializing at the
    blank forces a point over the unit with silent second reading
    to represent the unit. -/
theorem finish_fix (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a u y, Q k e → CrossReading Q e f d e a u → Contact.Agree Q e y u →
      (∀ b, Contact.A Q f b → ¬ Q y b) → (Q k y ↔ Q e u))
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (fs : Q f s) (xe : Q x e)
    (silent : ∀ b, Contact.A Q f b → ¬ Q x b) : Contact.Row Q x e := by
  apply single_pin sym flat reg split resolve ee xe
  intro k ke
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    reach_quiet sym flat reg fs quiet fb (.inl am_refl) (sym _ _ eb)
  apply (reach_contact sym resolve x k).resolve_right
  intro no
  apply reach_off sym flat reg target ee fe (.inl am_refl) (.inl am_refl) ee fs
  right
  rintro ⟨d,ed,fd⟩
  exact no ((law f d quiet (sym _ _ ed) (sym _ _ fd) k o e x ke (corner_one zero fe)
    (reach_read sym flat ee (.inl am_refl) xe ee) silent).mpr ee)

/-- Equalize d with the blank. Its silent reference must see the
    unit, otherwise d is the unit but also meets a silent point.
    The resulting witness is the only inverse needed here. -/
theorem finish_inverse (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a u y, Q k e → CrossReading Q e f d e a u → Contact.Agree Q e y u →
      (∀ b, Contact.A Q f b → ¬ Q y b) → (Q k y ↔ Q e u))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (de : Q d e) (df : Q d f) :
    ∃ n, CrossReading Q e f d e n o := by
  obtain ⟨k,t,kt,same⟩ := eq d o
  have silent (b : X) (kb : Contact.A Q k b) (db : Q d b) := zero b ((same b kb).mp db)
  rcases resolve e k with ⟨i,ei,ki⟩|⟨a,z,ka⟩
  · obtain ⟨x,kx,ex⟩ := reg _ _ _ _ (sym _ _ ki) ee (local_incidence ei)
    have xo : Contact.Agree Q d x o := fun b db =>
      ⟨fun xb => (reach_quiet sym flat reg de silent db kx (sym _ _ xb)).elim,fun ob => (zero b ob).elim⟩
    obtain ⟨u,fu,xu⟩ := reach_self sym flat reg resolve target (sym _ _ df) x
    obtain ⟨n,en,un⟩ := reach_project sym flat reg resolve de u
    exact ⟨n,.inl am_refl,en,.inr (fun ⟨j,_,oj⟩ => zero j oj),u,x,fu,un,
        reach_read sym flat ee (.inl am_refl) (sym _ _ ex) ee,xu,xo⟩
  have row := finish_fix sym flat reg target split resolve zero ee law
    (fun b eb kb => z b ((ka b eb).mp kb)) kt de silent
  exact (quiet e (.inl am_refl) (sym _ _ ((row f).mp df))).elim

/-- A live row cannot be invisible from both axes. The two final
    answers on the same contact would be positive and negative. -/
theorem finish_double (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a u y, Q k e → CrossReading Q e f d e a u → Contact.Agree Q e y u →
      (∀ b, Contact.A Q f b → ¬ Q y b) → (Q k y ↔ Q e u))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (fs : Q f s) (xt : Q x t)
    (silent : ∀ b, Contact.A Q f b → ¬ Q x b) (miss : ∀ b, Contact.A Q e b → ¬ Q x b) : False := by
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    reach_quiet sym flat reg fs quiet fb (.inl am_refl) (sym _ _ eb)
  apply reach_off sym flat reg target fs quiet (.inl am_refl) (.inl am_refl) fs ee
  right
  rintro ⟨d,fd,ed⟩
  have de := sym _ _ ed
  have df := sym _ _ fd
  obtain ⟨n,inv⟩ := finish_inverse sym flat reg target split resolve zero ee law eq quiet de df
  have rule := law f d quiet de df
  apply reach_off sym flat reg target xt miss (.inl am_refl) (.inl am_refl) xt ee
  right
  rintro ⟨k,xk,ek⟩
  have ke := sym _ _ ek
  have xo : Contact.Agree Q e x o :=
    fun i ei => ⟨fun hit => (miss i ei hit).elim,fun hit => (zero i hit).elim⟩
  exact zero e (sym _ _ ((rule k n o x ke inv xo silent).mp (sym _ _ xk)))

end

/-! ## RHFinishCompare -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k l m n p q r s t u v w x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Equal readings of aligned inputs give equal rows if the
    reference contacts a member of their direction. -/
theorem finish_separate (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (ik : Q i k) (ia : Contact.A Q i a) (ib : Contact.A Q i b)
    (ab : Contact.Agree Q k a b) : Contact.Row Q a b := by
  have go {u v : X} (iu : Contact.A Q i u) (iv : Contact.A Q i v)
      (same : Contact.Agree Q k u v) (j : X) (uj : Q u j) : Q v j := by
    obtain ⟨t,kt,ut⟩ := reg i u k j ik uj iu
    have uv := (flat i u k j ik uj iu v).mp iv
    exact (ge_touch (frame_direction.mp uv) ut ((same t kt).mp ut) j).mp uj
  exact fun j => ⟨go ia ib ab j,go ib ia (fun t kt => (ab t kt).symm) j⟩

/-- Even if the two evaluations originally used different
    representatives of the second reading, they agree. If k cannot
    see f, k itself represents e and the second input is irrelevant. -/
theorem finish_compare (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (tag : ∀ k x a, Q k e → (RawRead Q e k x a ↔
      Contact.A Q e a ∧ Contact.Agree Q k x a))
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a u y, Q k e → CrossReading Q e f d e a u → Contact.Agree Q e y u →
      (∀ b, Contact.A Q f b → ¬ Q y b) → (Q k y ↔ Q e u))
    (test : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q)
    (run : Contact.Reproduce Q e) :
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v w, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v →
      CrossReading Q e f d e z w → Contact.Row Q v w := by
  rintro f d quiet de df k a b z u v w ke
    ⟨ea,_,ez,r,x,fr,rb,xa,xr,xz⟩ ⟨_,_,eu,t,p,ft,ta,pe,pt,pu⟩
    ⟨_,_,ev,l,y,fl,lb,yu,yl,yv⟩ ⟨_,_,ew,s,q,fs,sz,qe,qs,qw⟩
  have ka := (tag k x z ke).mpr ⟨ez,xz⟩
  have kv := (tag k y v ke).mpr ⟨ev,yv⟩
  have dw := (tag d q w de).mpr ⟨ew,qw⟩
  have dp := (tag d p u de).mpr ⟨eu,pu⟩
  have dt := ((tag d t a de).mpr ⟨ea,ta⟩).2.1
  have ds := ((tag d s z de).mpr ⟨ez,sz⟩).2.1
  have ex := (tag e x a ee).mpr ⟨ea,xa⟩
  have ey := (tag e y u ee).mpr ⟨eu,yu⟩
  have same : Contact.Match Q k y d q := by
    rcases resolve f k with ⟨i,fi,ki⟩|⟨j,empty,kj⟩
    · have il := flat f i d k (sym _ _ df) (sym _ _ ki) fi
      have rl := finish_separate flat reg (sym _ _ ki) ((il r).mp fr) ((il l).mp fl)
        (fun j kj => (rb j kj).trans (lb j kj).symm)
      have xy : Contact.Agree Q f x y :=
        fun j fj => (xr j fj).trans ((rl j).trans (yl j fj).symm)
      exact test f d quiet de df k x y p q t s ke ((pe e (.inl am_refl)).mpr ee)
        ((qe e (.inl am_refl)).mpr ee) ft fs xy pt qs (raw_chain dt (raw_flip ex.2.1))
        (raw_chain dp.2.1 (raw_flip ey.2.1)) (raw_chain ds (raw_flip ka.2.1))
    have row := finish_fix sym flat reg target split resolve zero ee law quiet (sym _ _ df)
      ke (fun j fj h => empty j ((kj j fj).mp h))
    have fe (j : X) (fj : Contact.A Q f j) (ej : Q e j) :=
      reach_quiet sym flat reg (sym _ _ df) quiet fj (.inl am_refl) (sym _ _ ej)
    have left {m n : X} (en : Contact.A Q e n) (mn : Contact.Agree Q e m n) :
        Contact.Match Q k m e n :=
      ((tag k m n ke).mpr ⟨en,fun j kj => mn j ((flat k e e e ke ee (.inl (am_rev row)) j).mp kj)⟩).2.1
    have au : Contact.Agree Q f a u :=
      fun j fj => ⟨fun h => (reach_quiet sym flat reg ee fe ea fj h).elim,
        fun h => (reach_quiet sym flat reg ee fe eu fj h).elim⟩
    have ko := left ea (show Contact.Agree Q e a a from fun _ _ => Iff.rfl)
    have ku := left eu (show Contact.Agree Q e u u from fun _ _ => Iff.rfl)
    have oa := raw_chain (raw_flip (left ea xa)) ka.2.1
    have out := test f d quiet de df k a u p q t s ke
      ((pe e (.inl am_refl)).mpr ee) ((qe e (.inl am_refl)).mpr ee)
      ft fs au pt qs dt dp.2.1 (raw_chain ds (raw_flip (raw_chain ko oa)))
    exact raw_chain (left eu yu) (raw_chain (raw_flip ku) out)
  exact raw_unique sym ee run kv (raw_of_match sym ee run ew (raw_chain same dw.2.1))

end

/-! ## RHSingleDiagonal -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k l n s t u v x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- A live point cannot be silent at both e and a live f silent
    there. A hypothetical common hit with e would realize the
    reading (blank, blank, unit). Composing at the inverse makes
    blank and unit the same row. Both auxiliary hits enter only
    inside a proof of False. -/
theorem single_double (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (fs : Q f s) (xt : Q x t)
    (silent : ∀ b, Contact.A Q f b → ¬ Q x b) (miss : ∀ b, Contact.A Q e b → ¬ Q x b) : False := by
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    reach_quiet sym flat reg fs quiet fb (.inl am_refl) (sym _ _ eb)
  apply reach_off sym flat reg target fs quiet (.inl am_refl) (.inl am_refl) fs ee
  right
  rintro ⟨d,fd,ed⟩
  have de := sym _ _ ed
  have df := sym _ _ fd
  obtain ⟨n,inv⟩ := single_inverse sym flat reg target split resolve zero ee law eq quiet de df
  have rule := law f d quiet de df
  apply reach_off sym flat reg target xt miss (.inl am_refl) (.inl am_refl) xt ee
  right
  rintro ⟨k,xk,ek⟩
  have ke := sym _ _ ek
  have blank (i : X) : Contact.A Q i o := .inr (fun ⟨j,_,oj⟩ => zero j oj)
  have id : CrossReading Q e f k n o n :=
    ⟨inv.2.1,blank e,inv.2.1,o,n,blank f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
      fun i fi => ⟨fun ni => (reach_quiet sym flat reg ee fe inv.2.1 fi ni).elim,
        fun oi => (zero i oi).elim⟩,fun _ _ => Iff.rfl⟩
  have flip : CrossReading Q e f k o o e :=
    ⟨blank e,blank e,.inl am_refl,o,x,blank f,fun _ _ => Iff.rfl,
      fun i ei => ⟨fun xi => (miss i ei xi).elim,fun oi => (zero i oi).elim⟩,
      fun i fi => ⟨fun xi => (silent i fi xi).elim,fun oi => (zero i oi).elim⟩,
      reach_read sym flat ke (.inl am_refl) xk ek⟩
  have oe := reach_unique sym flat reg target zero ee fe rule n o e inv
    ((rule k n o n o e ke id inv).mp flip)
  exact zero e ((oe e).mpr ee)

/-- If a perpendicular reference contacts itself, no joint contact
    d of the two units can contact itself. Otherwise the unit is
    fixed by adding itself. Composition at its inverse would give
    two distinct outputs at the blank. -/
theorem single_corner (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (ff : Q f f)
    (de : Q d e) (df : Q d f) : ¬ Q d d := by
  intro dd
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    reach_quiet sym flat reg ff quiet fb (.inl am_refl) (sym _ _ eb)
  have rule := law f d quiet de df
  have fixed : CrossReading Q e f d e e e :=
    ⟨.inl am_refl,.inl am_refl,.inl am_refl,f,d,.inl am_refl,
      reach_read sym flat de (.inl am_refl) (sym _ _ df) (sym _ _ de),
      reach_read sym flat ee (.inl am_refl) de ee,
      reach_read sym flat ff (.inl am_refl) df ff,
      reach_read sym flat de (.inl am_refl) dd (sym _ _ de)⟩
  obtain ⟨n,inv⟩ := single_inverse sym flat reg target split resolve zero ee law eq quiet de df
  have collapse := (rule d e n o e o de inv fixed).mp inv
  have oe := reach_unique sym flat reg target zero ee fe rule o o e collapse (corner_one zero fe)
  exact zero e ((oe e).mpr ee)

/-- Produce an actual live point missing its own contact.
    A common reading supplies a joint point or a forbidden double
    silence. No finite search or classical choice is needed. -/
theorem single_missing (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) :
    ∃ x y, Q x y ∧ ¬ Q x x := by
  obtain ⟨f,s,fs,same⟩ := eq e o
  have quiet (b : X) (eb : Contact.A Q e b) (fb : Q f b) : False :=
    reach_quiet sym flat reg ee (fun t ft et => zero t ((same t ft).mp et))
      eb (.inl am_refl) (sym _ _ fb)
  rcases reach_contact sym resolve f f with ff|miss
  · obtain ⟨h,t,ht,agree⟩ := eq e f
    rcases resolve h e with ⟨d,hd,ed⟩|⟨b,z,eb⟩
    · have de := sym _ _ ed
      have df := sym _ _ ((agree d hd).mp ed)
      exact ⟨d,e,de,single_corner sym flat reg target split resolve zero ee law eq quiet ff de df⟩
    have silent (i : X) (hi : Contact.A Q h i) (ei : Q e i) := z i ((eb i hi).mp ei)
    have miss (i : X) (ei : Contact.A Q e i) (hi : Q h i) :=
      reach_quiet sym flat reg ee silent ei (.inl am_refl) (sym _ _ hi)
    have other (i : X) (fi : Contact.A Q f i) (hi : Q h i) :=
      reach_quiet sym flat reg ff (fun l hl fl => silent l hl ((agree l hl).mpr fl))
        fi (.inl am_refl) (sym _ _ hi)
    exact (single_double sym flat reg target split resolve zero ee law eq quiet fs ht other miss).elim
  exact ⟨f,s,fs,miss⟩

/-- The converse requires no composition, marked unit or motion. -/
theorem single_split (sym : ∀ x y, Q x y → Q y x)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (bad : ∃ x y, Q x y ∧ ¬ Q x x) :
    ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t := by
  obtain ⟨x,j,xj,no⟩ := bad
  obtain ⟨v,xv,hit⟩ := report_internal (cancel_fixed point) resolve xj
  rcases xv with row|off
  · exact (no ((row x).mp (sym _ _ hit))).elim
  exact ⟨x,v,j,x,xj,sym _ _ hit,off⟩

end

/-! ## RHSingleInputs -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k l m s t u v w x y z : X}
variable {K L : X → X → X → Prop}
variable {A : X → X → Prop}

/-- Restrict the old comparison to one input. Its old witness
    satisfies the two requested labels simultaneously. -/
theorem single_forget (common : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j) :
    ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i := by
  intro k y t s kt ys off
  obtain ⟨a,ya,keep⟩ := common k y t s kt ys off
  refine ⟨a,ya,?_⟩
  rintro x u v l m xu xv silent ⟨i,li,mi,xi⟩
  obtain ⟨j,send,uj,vj⟩ := keep x x i u v xi xi xu xv
  exact silent ⟨j,send l li,send m mi,uj,vj⟩

theorem single_necessary (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨_,bad,sym,point,resolve,gap,check,eq,law⟩ := reach_necessary s
  exact ⟨single_split sym point resolve bad,sym,point,resolve,single_forget gap,check,eq,law⟩

end

/-! ## RHPivotInputs -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k l r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A : X → X → Prop}

/-- Coverage and both diagonal facts precede the unit step.
    The path exchange test is still used to obtain Q e e. -/
theorem pivot_recover (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧ (∃ o, Origin Q o) ∧
    (∀ a i x t, Q a i → Q x t → ∃ z j l, Q a j ∧ Q z j ∧ Q z l ∧ Q x l) ∧
    ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u := by
  obtain ⟨split,sym,point,resolve,carry,check,eq,law⟩ := h
  have ee := single_unit point resolve check
  obtain ⟨o,zero⟩ := single_blank split resolve eq
  have target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v :=
    fun _ _ => report_internal (cancel_fixed point) resolve
  have flat := pivot_flat sym carry
  have reg := pivot_transfer carry
  have bad := single_missing sym flat reg target split resolve zero ee law eq
  have span := reach_bridge sym flat reg target bad resolve zero ee law eq
  exact ⟨ee,bad,cancel_fixed point,⟨o,zero⟩,span,fun _ _ _ _ ai bj ab =>
    reach_total sym flat reg (reach_cases point resolve) span ab ai bj⟩

/-- Reconstruct all the disjoint comparisons before selection. -/
theorem pivot_supply (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a ∧
      ∀ x u v, ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨split,sym,point,resolve,carry,step,check,eq,law⟩ := h
  obtain ⟨ee,bad,_,_,span,cover⟩ :=
    pivot_recover (Q:=Q) (e:=e) ⟨split,sym,point,resolve,carry,check,eq,law⟩
  exact ⟨ee,bad,sym,point,resolve,pivot_gap sym resolve carry step span cover ee,check,eq,law⟩

/-- Unit displacement, perpendicular output and preservation of
    directional agreement precede selection. -/
theorem pivot_inputs (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a ∧
      ∀ x u v, ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  reach_inputs (pivot_supply h)

theorem pivot_necessary (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a ∧
      ∀ x u v, ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨split,sym,point,resolve,gap,check,eq,law⟩ := single_necessary s
  exact ⟨split,sym,point,resolve,pivot_carry sym resolve gap,
    pivot_restrict sym point resolve gap s.1,check,eq,law⟩

end

/-! ## RHTableOwn -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e a b c i j k l m p q r s t u v x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- The old cell equation is the identity change at the mark. -/
theorem table_cells (h : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) :
    ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a := by
  intro x y
  obtain ⟨u,v,l,r,xy,all⟩ := h e x y (.inl rfl)
  exact ⟨e,u,u,v,l,r,xy,fun a => all Eq Eq (repeat_paired.mpr (sc_refl Q)) x y a rfl rfl⟩

/-- Detection transfers through cell equality, even at a reference
    without a diagonal contact. -/
theorem table_transfer (read : RawRead Q k x y a) (m : Contact.Match Q i j k a) :
    RawRead Q k i j a := by
  refine ⟨read.1,m,?_⟩
  rcases read.2.2 with z|⟨H,G,b,p,xb,by'⟩
  · exact .inl z
  obtain ⟨c,ic⟩ := p.1.1 i
  exact .inr ⟨H,G,c,p,ic,(raw_chain m (raw_flip read.2.1) H G p c b ic xb).mpr by'⟩

/-- The aligned points return their own names in their own direction
    after any paired change. -/
theorem table_own (h : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a))
    (p : Contact.Paired Q H G) (kt : Q k t) (ki : H k i) (xj : G x j) :
    Contact.A Q k x ↔ RawRead Q k i j x := by
  refine ⟨?_,fun r => r.1⟩
  intro kx
  obtain ⟨_,_,_,_,_,all⟩ := h k k x (.inr ⟨t,kt⟩)
  have r := (all Eq Eq (repeat_paired.mpr (sc_refl Q)) k x x rfl rfl).mp ⟨kx,raw_self⟩
  exact table_transfer r ((all H G p i j x ki xj).mpr r).2

theorem table_detect (h : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a))
    (kt : Q k t) (xs : Q x s) (kx : Contact.A Q k x) :
    ∃ H G i, Contact.Paired Q H G ∧ H k i ∧ Q i x :=
  ((table_own h (repeat_paired.mpr (sc_refl Q)) kt rfl rfl).mp kx).2.2.resolve_left
    (fun z => z s xs)

/-- Two detections put every live aligned point in the orbit. -/
theorem table_orbit (h : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) :
    ∀ k x t s, Q k t → Q x s → Contact.A Q k x →
      ∃ H G, Contact.Paired Q H G ∧ H k x := by
  intro k x t s kt xs kx
  obtain ⟨_,_,i,p,ki,ix⟩ := table_detect h kt xs kx
  obtain ⟨_,_,j,q,kj,ji⟩ := table_detect h kt ix ((p.1.2.2 ki k).mp (.inl am_refl))
  have xj := (q.1.2.2 kj x).mp (local_incidence kx)
  have sym := (self_return_iff.mp (table_cells h)).1
  have row := ge_touch (frame_direction.mp xj) (sym _ _ ix) ji
  exact ⟨_,_,reread_names q,j,kj,am_rev row⟩

/-- A common reconstructed output under all paired changes implies
    invariance of the entire comparison table. -/
theorem table_commute (h : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) :
    hs_pair_order Q := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp (table_cells h)
  apply reread_invariant.mpr
  intro H G p x y i j xi yj
  obtain ⟨a,r⟩ := ((raw_whole sym ee).mp whole).2 x y
  obtain ⟨_,_,_,_,_,all⟩ := h e x y (.inl rfl)
  have out := (all Eq Eq (repeat_paired.mpr (sc_refl Q)) x y a rfl rfl).mp ⟨r.1,r.2.1⟩
  exact raw_chain r.2.1 (raw_flip ((all H G p i j a xi yj).mpr out).2)

/-- Point recognition, reciprocal perpendicularity and order
    at the unit follow from universal return. -/
theorem table_recover (h : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) :
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) := by
  have cells := table_cells h
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  have quiet := (reread_directions cells).2.1.mpr (table_orbit h)
  have diag : ∀ x a, RawRead Q e x x a → (Origin Q a ↔ Origin Q x) := by
    intro x a r
    constructor
    · intro za j xj
      obtain ⟨H,G,i,p,xi,ix⟩ := table_detect h xj xj (.inl am_refl)
      obtain ⟨s,es⟩ := p.1.1 e
      exact za s (sym _ _ ((r.2.1 H G p i s xi es).mp ix))
    intro zx
    rcases r.2.2 with z|⟨_,_,i,_,_,ix⟩
    · exact z
    exact (zx i (sym _ _ ix)).elim
  have point := reread_recognize sym ((raw_whole sym ee).mp whole).2 diag
  exact ⟨cells,cancel_fixed point,quiet,(reread_transpose cells).mpr (table_commute h)⟩

end

/-! ## RHTableShift -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b d i k m n p t u v w x y z : X}
variable {h : X}
variable {A B T : X → X → Prop}

theorem table_agree (sym : ∀ x y, Q x y → Q y x)
    (m : Slide Q f M) (ke : Q k e) (xu : M x u) (yv : M y v)
    (same : Contact.Agree Q k x y) : Contact.Agree Q k u v :=
  (frame_directional sym).mpr
    ((m.toParallel.compare (fun z => z e ke) xu yv).mp ((frame_directional sym).mp same))

/-- Any two points with a common transverse reading are connected by
    one of the slides recovered from the marked solution. -/
theorem table_move (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (slide : Slide Q f T)
    (oe : T o e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (tp : Contact.Agree Q f t p) : ∃ M, Slide Q f M ∧ M t p := by
  have run := ((raw_whole sym ee).mp whole).1
  obtain ⟨a,ea,ta⟩ := raw_projection sym ee whole t
  obtain ⟨b,eb,pb⟩ := raw_projection sym ee whole p
  obtain ⟨_,A,ma,oa,_⟩ := axis_sum_total sym ee zero run slide oe (frame_direction.mp ea) o
  obtain ⟨_,B,mb,ob,_⟩ := axis_sum_total sym ee zero run slide oe (frame_direction.mp eb) o
  have n := axis_slide_chain (axis_slide_back ma) mb
  obtain ⟨w,h⟩ := n.toParallel.total t
  have same := table_agree sym n ee h (show ∃ y, A y a ∧ B y b from ⟨o,oa,ob⟩) ta
  have keep := (frame_directional sym).mpr (n.along h)
  have row := both w p (fun i ei => (same i ei).trans (pb i ei).symm)
    (fun i fi => (keep i fi).symm.trans (tp i fi))
  exact ⟨_,axis_slide_sat n,w,h,row⟩

/-- Transfer a matching comparison through one slide, using its value on
    the marked axis as the shared witness. -/
theorem table_carry (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (whole : WholeReading Q e)
    (tag : ∀ k x a, Q k e → (RawRead Q e k x a ↔
      Contact.A Q e a ∧ Contact.Agree Q k x a))
    (axis : ∀ a, Contact.Agree Q f a e ↔ Contact.A Q e a)
    (m : Slide Q f M) (de : Q d e) (ke : Q k e) (tp : M t p) (xy : M x y)
    (dt : Contact.Match Q d t k x) : Contact.Match Q d p k y := by
  obtain ⟨run,total⟩ := (raw_whole sym ee).mp whole
  obtain ⟨a,h⟩ := total d t
  have kx := raw_of_match sym ee run h.1 (raw_chain (raw_flip dt) h.2.1)
  obtain ⟨b,ab⟩ := m.toParallel.total a
  have keep := (frame_directional sym).mpr (m.along ab)
  have eb := (axis b).mp (fun i fi => (keep i fi).symm.trans ((axis a).mpr h.1 i fi))
  have dp := (tag d p b de).mpr ⟨eb,table_agree sym m de tp ab ((tag d t a de).mp h).2⟩
  have ky := (tag k y b ke).mpr ⟨eb,table_agree sym m ke xy ab ((tag k x a ke).mp kx).2⟩
  exact raw_chain dp.2.1 (raw_flip ky.2.1)

end

/-! ## RHTransitLink -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e f a b c i j k r s t u v x y : X}
variable {g h : X}
variable {A B H G : X → X → Prop}

/-- Two ordered pairs pass the same tests invariant under projection.
    Each projection uses (4) and (5) on the original table. Nothing is
    required to move, and no choice of an output is made. -/
def ProjectionLink (Q : X → X → Prop) (e x y u v : X) : Prop :=
  ∀ B : X → X → Prop,
    (∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
      ∀ k r s a b, Q k e → Contact.Agree Q f r s →
        Contact.A Q e a → Contact.A Q e b →
        Contact.Agree Q k r a → Contact.Agree Q k s b → (B r s ↔ B a b)) →
    (B x y ↔ B u v)

theorem transit_rev (h : ProjectionLink Q e x y u v) : ProjectionLink Q e u v x y :=
  fun B ok => (h B ok).symm

theorem transit_join (h : ProjectionLink Q e x y u v) (g : ProjectionLink Q e u v i j) :
    ProjectionLink Q e x y i j :=
  fun B ok => (h B ok).trans (g B ok)

theorem transit_edge (fi : Q f i) (off : ∀ t, Contact.A Q e t → ¬ Q f t)
    (ke : Q k e) (xy : Contact.Agree Q f x y) (ea : Contact.A Q e a)
    (eb : Contact.A Q e b) (xa : Contact.Agree Q k x a) (yb : Contact.Agree Q k y b) :
    ProjectionLink Q e x y a b :=
  fun _ ok => ok f i fi off k x y a b ke xy ea eb xa yb

/-- At a common first name, the unit test transports the original
    contact answer in both directions. -/
theorem transit_contact (unit : ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b))
    (ea : Contact.A Q e a) (eb : Contact.A Q e b) (ec : Contact.A Q e c)
    (h : ProjectionLink Q e a b a c) : Q e b ↔ Q e c :=
  ⟨fun b => (unit _ _ ea ec).mpr (transit_join ((unit _ _ ea eb).mp b) h),
   fun c => (unit _ _ ea eb).mpr (transit_join ((unit _ _ ea ec).mp c) (transit_rev h))⟩

/-- A paired comparison can be pulled back on the second side. -/
theorem transit_pull (sym : ∀ x y, Q x y → Q y x)
    (pair : Contact.Paired Q H G) (ux : G u x) (vy : G v y)
    (xy : Contact.Agree Q k x y) : Contact.Agree Q k u v := by
  intro i ki
  obtain ⟨j,ij⟩ := pair.1.1 i
  have kj := (pair.1.2.2 ij k).mp ki
  have flip (a b : X) : Q a b ↔ Q b a := ⟨sym a b,sym b a⟩
  exact (flip u i).trans ((pair.2.2 ij ux).trans ((flip j x).trans
    ((xy j kj).trans ((flip y j).trans ((pair.2.2 ij vy).symm.trans (flip i v))))))

end

/-! ## RHRecenterLink -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b i j k l r s t u v x y z : X}
variable {g h : X}
variable {A B : X → X → Prop}

/-- Test ordered pairs by all predicates invariant under joint
    projection at every self-contacting mark. No mark is an argument. -/
def PairLink (Q : X → X → Prop) (x y u v : X) : Prop :=
  ∀ B : X → X → Prop,
    (∀ e, Q e e → ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
      ∀ k r s a b, Q k e → Contact.Agree Q f r s →
        Contact.A Q e a → Contact.A Q e b →
        Contact.Agree Q k r a → Contact.Agree Q k s b → (B r s ↔ B a b)) →
    (B x y ↔ B u v)

theorem recenter_rev (h : PairLink Q x y u v) : PairLink Q u v x y :=
  fun B good => (h B good).symm

theorem recenter_join (h : PairLink Q x y u v) (g : PairLink Q u v i j) :
    PairLink Q x y i j :=
  fun B good => (h B good).trans (g B good)

theorem recenter_local (ee : Q e e) (h : ProjectionLink Q e x y u v) :
    PairLink Q x y u v :=
  fun B good => h B (good e ee)

/-- Return of contacts entails row cancellation at any common start.
    This needs neither cell return nor geometry. -/
theorem recenter_cancel (ret : ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t)
    (h : PairLink Q x y x z) : Contact.Row Q y z := by
  intro t
  constructor
  · intro yt
    obtain ⟨o,a,u,zero,left,right,ut⟩ := (ret x y t).mp yt
    exact (ret x z t).mpr ⟨o,a,u,zero,recenter_join (recenter_rev h) left,right,ut⟩
  intro zt
  obtain ⟨o,a,u,zero,left,right,ut⟩ := (ret x z t).mp zt
  exact (ret x y t).mpr ⟨o,a,u,zero,recenter_join h left,right,ut⟩

/-- Conversely one link to a blank endpoint per positive entry
    and row cancellation reconstruct the table. -/
theorem recenter_split :
    (∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) ↔
    (∀ x y t, Q y t → ∃ o a, Origin Q o ∧ PairLink Q x y a o) ∧
    ∀ x y z, PairLink Q x y x z → Contact.Row Q y z := by
  constructor
  · intro ret
    refine ⟨?_,fun x y z => recenter_cancel ret⟩
    intro x y t yt
    obtain ⟨o,a,_,zero,left,_⟩ := (ret x y t).mp yt
    exact ⟨o,a,zero,left⟩
  rintro ⟨all,one⟩ x y t
  constructor
  · intro yt
    obtain ⟨o,a,zero,left⟩ := all x y t yt
    exact ⟨o,a,y,zero,left,recenter_rev left,yt⟩
  rintro ⟨_,_,_,_,l,r,hit⟩
  exact (one _ _ _ (recenter_join l r) t).mpr hit

end

/-! ## RHActiveLink -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q H G A B : X → X → Prop}
variable {e f i j k t u v w x y z a b c d : X}

theorem active_rev (h : ActiveLink Q x y u v) : ActiveLink Q u v x y :=
  fun B good => (h B good).symm

theorem active_join (h : ActiveLink Q x y u v) (g : ActiveLink Q u v i j) :
    ActiveLink Q x y i j :=
  fun B good => (h B good).trans (g B good)

theorem active_of_link (h : PairLink Q x y u v) : ActiveLink Q x y u v :=
  fun B good => h B (fun e ee f i fi miss k r s a b ke =>
    good e ee f i fi miss k r s a b (fun quiet => quiet e (.inl am_refl) ke))

/-- Return through either kind of link produces an actual contact in the
    reading direction, even when all we know is the negation of silence. -/
theorem active_normal (L : X → X → X → X → Prop)
    (back : ∀ {r s a b}, L r s a b → L a b r s)
    (join : ∀ {r s a b p q}, L r s a b → L a b p q → L r s p q)
    (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      L x k d o ∧ L d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) :
    ∀ e k, Q e e → ¬ (∀ t, Contact.A Q e t → ¬ Q k t) →
      ∃ w, Q w e ∧ ∀ a, Contact.A Q w a ↔ Contact.A Q k a := by
  have go {r s b t : X} (l : L r s r b) (st : Q s t) : Q b t := by
    obtain ⟨o,d,z,zero,left,rest⟩ := (h r s t).mp st
    exact (h r b t).mpr ⟨o,d,z,zero,join (back l) left,rest⟩
  have same {r s b : X} (l : L r s r b) : Contact.Row Q s b :=
    fun _ => ⟨go l,go (back l)⟩
  have sym (a b : X) (ab : Q a b) : Q b a := by
    obtain ⟨_,_,c,_,l,r,bc,_⟩ := (h a a b).mp ab
    obtain ⟨o,d,u,zero,left,right,cu,test⟩ := (h b b c).mp bc
    exact (h b b a).mpr ⟨o,d,u,zero,left,right,(same (join l r) u).mpr cu,test⟩
  intro e k ee active
  obtain ⟨o,d,z,zero,left,right,_,test⟩ := (h k e e).mp ee
  have ez := same (join left right)
  rcases test with quiet|⟨H,G,p,hit⟩
  · apply False.elim
    apply active
    intro t et kt
    have zt := local_incidence (frame_direction.mpr
      (am_along (frame_direction.mp (local_incidence et)) ez))
    exact zero t ((quiet t zt).mp kt)
  obtain ⟨u,zu⟩ := p.1.1 z
  obtain ⟨v,vk⟩ := p.2.1.2.1 k
  obtain ⟨w,wv⟩ := p.2.1.2.1 v
  have uv := hit Eq Eq (repeat_paired.mpr (sc_refl Q)) z k u v rfl rfl zu vk
  have zw := (p.2.2 zu wv).mpr uv
  refine ⟨w,sym e w ((ez w).mpr zw),?_⟩
  intro a
  have dir := (p.2.1.2.2 wv a).trans (p.2.1.2.2 vk a)
  exact ⟨fun wa => local_incidence (dir.mp (local_incidence wa)),
    fun ka => local_incidence (dir.mpr (local_incidence ka))⟩

/-- Changing the reference within its direction leaves both projected
    readings untouched. The resulting links agree on every pair. -/
theorem active_links (normal : ∀ e k, Q e e → ¬ (∀ t, Contact.A Q e t → ¬ Q k t) →
      ∃ w, Q w e ∧ ∀ a, Contact.A Q w a ↔ Contact.A Q k a) :
    ∀ x y u v, ActiveLink Q x y u v ↔ PairLink Q x y u v := by
  intro x y u v
  refine ⟨?_,active_of_link⟩
  intro link B good
  apply link
  intro e ee f i fi miss k r s a b active rs ea eb ra sb
  obtain ⟨w,we,dir⟩ := normal e k ee active
  exact good e ee f i fi miss w r s a b we rs ea eb
    (fun t wt => ra t ((dir t).mp wt)) (fun t wt => sb t ((dir t).mp wt))

theorem active_forward (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v) := by
  have links := active_links (active_normal (ActiveLink Q) active_rev active_join h)
  intro x k t
  apply (h x k t).trans
  constructor
  · rintro ⟨o,d,z,zero,l,r,rest⟩
    exact ⟨o,d,z,zero,(links _ _ _ _).mp l,(links _ _ _ _).mp r,rest⟩
  rintro ⟨o,d,z,zero,l,r,rest⟩
  exact ⟨o,d,z,zero,active_of_link l,active_of_link r,rest⟩

theorem active_equivalent :
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) ↔
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) := by
  refine ⟨active_forward,?_⟩
  intro h
  have links := active_links (active_normal (PairLink Q) recenter_rev recenter_join h)
  intro x k t
  apply (h x k t).trans
  constructor
  · rintro ⟨o,d,z,zero,l,r,rest⟩
    exact ⟨o,d,z,zero,active_of_link l,active_of_link r,rest⟩
  rintro ⟨o,d,z,zero,l,r,rest⟩
  exact ⟨o,d,z,zero,(links _ _ _ _).mp l,(links _ _ _ _).mp r,rest⟩

end

/-! ## RHAffineScale -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
variable {X : Type} {Q H G : X → X → Prop}
variable {x y u v i j k z e f a b c d p q r s t w g h m : X}

/-- The column partner returns every test in the same direction. -/
theorem affine_motion_read (m : Contact.Paired Q H G)
    (xu : H x u) (yv : H y v) (k : X) (h : Contact.Agree Q k x y) :
    Contact.Agree Q k u v := by
  intro t kt
  obtain ⟨b,bt⟩ := m.2.1.2.1 t
  exact (m.2.2 xu bt).symm.trans ((h b ((m.2.1.2.2 bt k).mpr kt)).trans (m.2.2 yv bt))

theorem affine_motion_row (m : Contact.Paired Q H G)
    (ax : H a x) (ay : H a y) : Contact.Row Q x y := by
  intro t
  obtain ⟨s,st⟩ := m.2.1.2.1 t
  exact (m.2.2 ax st).symm.trans (m.2.2 ay st)

/-- Every generating projection remains a projection with the
    same test directions. Output membership has to hold for all
    names at the first pair. -/
theorem affine_motion_images (m : Contact.Paired Q H G)
    (cu : H c u) (dv : H d v) (link : ActiveLink Q a b c d)
    (first : ∀ g h, H a g → H b h → ActiveLink Q x y g h) :
    ActiveLink Q x y u v := by
  let F := fun i j => ∀ g h, H i g → H j h → ActiveLink Q x y g h
  have same : F a b ↔ F c d := by
    apply link
    intro e ee f i fi off k r s p q act rs ep eq rp sq
    have edge {w z g h : X} (rw : H r w) (sz : H s z) (pg : H p g) (qh : H q h) :
        ActiveLink Q w z g h :=
      fun _ good => good e ee f i fi off k w z g h act (affine_motion_read m rw sz f rs)
        ((m.1.2.2 pg e).mp ep) ((m.1.2.2 qh e).mp eq)
        (affine_motion_read m rw pg k rp) (affine_motion_read m sz qh k sq)
    constructor
    · intro old g h pg qh
      obtain ⟨w,rw⟩ := m.1.1 r
      obtain ⟨z,sz⟩ := m.1.1 s
      exact active_join (old w z rw sz) (edge rw sz pg qh)
    intro old w z rw sz
    obtain ⟨g,pg⟩ := m.1.1 p
    obtain ⟨h,qh⟩ := m.1.1 q
    exact active_join (old g h pg qh) (active_rev (edge rw sz pg qh))
  exact same.mp first u v cu dv

end

/-! ## RHTransitCompare -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e f a b c d i j k l p q s t u v x y : X}
variable {A H G : X → X → Prop}

/-- Matching both readings projects the two pairs to the very same pair. -/
theorem transit_meet (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (whole : WholeReading Q e) (tag : ∀ k x a, Q k e → (RawRead Q e k x a ↔
      Contact.A Q e a ∧ Contact.Agree Q k x a))
    (fi : Q f i) (off : ∀ t, Contact.A Q e t → ¬ Q f t)
    (de : Q d e) (ke : Q k e) (tp : Contact.Agree Q f t p) (xy : Contact.Agree Q f x y)
    (dt : Contact.Match Q d t k x) (dp : Contact.Match Q d p k y) :
    ProjectionLink Q e t p x y := by
  obtain ⟨run,total⟩ := (raw_whole sym ee).mp whole
  obtain ⟨a,ta⟩ := total d t
  obtain ⟨b,pb⟩ := total d p
  have xa := raw_of_match sym ee run ta.1 (raw_chain (raw_flip dt) ta.2.1)
  have yb := raw_of_match sym ee run pb.1 (raw_chain (raw_flip dp) pb.2.1)
  exact transit_join (transit_edge fi off de tp ta.1 pb.1
    ((tag d t a de).mp ta).2 ((tag d p b de).mp pb).2)
    (transit_rev (transit_edge fi off ke xy ta.1 pb.1
      ((tag k x a ke).mp xa).2 ((tag k y b ke).mp yb).2))

/-- Two linked pairs whose first readings match give the same answer
    to the contact test on their second readings. -/
theorem transit_answer (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (whole : WholeReading Q e) (tag : ∀ k x a, Q k e → (RawRead Q e k x a ↔
      Contact.A Q e a ∧ Contact.Agree Q k x a))
    (unit : ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b))
    (fi : Q f i) (off : ∀ t, Contact.A Q e t → ¬ Q f t)
    (de : Q d e) (ke : Q k e) (sq : Contact.Agree Q f s q) (xy : Contact.Agree Q f x y)
    (ds : Contact.Match Q d s k x) (link : ProjectionLink Q e s q x y) :
    Q d q ↔ Q k y := by
  obtain ⟨run,total⟩ := (raw_whole sym ee).mp whole
  obtain ⟨a,sa⟩ := total d s
  obtain ⟨b,qb⟩ := total d q
  obtain ⟨c,yc⟩ := total k y
  have xa := raw_of_match sym ee run sa.1 (raw_chain (raw_flip ds) sa.2.1)
  have left := transit_edge fi off de sq sa.1 qb.1
    ((tag d s a de).mp sa).2 ((tag d q b de).mp qb).2
  have right := transit_edge fi off ke xy sa.1 yc.1
    ((tag k x a ke).mp xa).2 ((tag k y c ke).mp yc).2
  have ans := transit_contact unit sa.1 qb.1 yc.1
    (transit_join (transit_rev left) (transit_join link right))
  have id := repeat_paired.mpr (sc_refl Q)
  exact (qb.2.1 Eq Eq id d e rfl rfl).trans (ans.trans (yc.2.1 Eq Eq id k e rfl rfl).symm)

/-- The three pairs can be linked in either order. Only one contact
    on the fourth corner is requested in this intermediate result. -/
theorem transit_bit (back : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a))
    (unit : ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b)) :
    ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d l k t p s q x y, Q d e → Q l e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t l x → Contact.Match Q d s k x →
      Contact.Match Q d p l y → (Q d q ↔ Q k y) := by
  obtain ⟨cells,_,quiet,_⟩ := table_recover back
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  have tag := finish_tag cells quiet
  intro f i fi off d l k t p s q x y de le ke tp sq xy ts pq dt ds dp
  have across := transit_meet sym ee whole tag fi off ee ee tp sq
    ((reread_agree sym (table_orbit back) e e t s ee).mpr ts)
    ((reread_agree sym (table_orbit back) e e p q ee).mpr pq)
  have side := transit_meet sym ee whole tag fi off de le tp xy dt dp
  exact transit_answer sym ee whole tag unit fi off de ke sq xy ds
    (transit_join (transit_rev across) side)

end

/-! ## RHTransitSlide -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b d i k m p q t u v w x y z : X}
variable {h : X}
variable {A R : X → X → Prop}

/-- In the reverse direction only, a slide provides a test of linkage.
    The two separations needed here use the same transverse direction. -/
theorem transit_keep (sym : ∀ x y, Q x y → Q y x)
    (sep : ∀ k, Q k e → Generation.Separates Q f k)
    (axis : ∀ a, Contact.Agree Q f a e ↔ Contact.A Q e a)
    (m : Slide Q f M) (ke : Q k e) (xy : Contact.Agree Q f x y)
    (ea : Contact.A Q e a) (eb : Contact.A Q e b)
    (xa : Contact.Agree Q k x a) (yb : Contact.Agree Q k y b) :
    (∃ z, M x z ∧ SameRow Q z y) ↔ (∃ z, M a z ∧ SameRow Q z b) := by
  have ab : Contact.Agree Q f a b :=
    fun i fi => ((axis a).mpr ea i fi).trans ((axis b).mpr eb i fi).symm
  constructor
  · rintro ⟨w,xw,wy⟩
    obtain ⟨z,az⟩ := m.toParallel.total a
    have wz := table_agree sym m ke xw az xa
    have af := (frame_directional sym).mpr (m.along az)
    exact ⟨z,az,sep k ke
      ((frame_directional sym).mp (fun i fi => (af i fi).symm.trans (ab i fi)))
      ((frame_directional sym).mp (fun i ki =>
        (wz i ki).symm.trans ((wy i).trans (yb i ki))))⟩
  rintro ⟨z,az,zb⟩
  obtain ⟨w,xw⟩ := m.toParallel.total x
  have wz := table_agree sym m ke xw az xa
  have xf := (frame_directional sym).mpr (m.along xw)
  exact ⟨w,xw,sep k ke
    ((frame_directional sym).mp (fun i fi => (xf i fi).symm.trans (xy i fi)))
    ((frame_directional sym).mp (fun i ki =>
      (wz i ki).trans ((zb i).trans (yb i ki).symm)))⟩

/-- Three projections suffice. Read x at e as a. At a joint contact d,
    the second-axis b reads as a, while at e it reads as the blank.
    The same slide transports all three readings. -/
theorem transit_three (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (de : Q d e) (df : Q d f)
    (axis : ∀ a, Contact.Agree Q f a e ↔ Contact.A Q e a)
    (m : Slide Q f M) (ou : M o u) (xy : M x y) : ProjectionLink Q e o u x y := by
  have run := ((raw_whole sym ee).mp whole).1
  have ff := (rot.1.edge fe fe).mpr ee
  have off (i : X) (ei : Contact.A Q e i) : ¬ Q f i :=
    hs_perp_line rot fe (frame_direction.mp ei)
  obtain ⟨a,ea,xa⟩ := raw_projection sym ee whole x
  obtain ⟨b,_,ab,silent⟩ := local_balance sym ee rot fe run de df ea
  obtain ⟨z,az⟩ := m.toParallel.total a
  obtain ⟨v,bv⟩ := m.toParallel.total b
  have stays {p q : X} (ep : Contact.A Q e p) (pq : M p q) : Contact.A Q e q :=
    (axis q).mp (fun i fi => (((frame_directional sym).mpr (m.along pq)) i fi).symm.trans
      ((axis p).mpr ep i fi))
  have eo : Contact.A Q e o := .inr (fun ⟨t,_,ot⟩ => zero t ot)
  have bo : Contact.Agree Q e b o := (frame_directional sym).mpr (fun i ei =>
    ⟨fun h => (silent i ei h).elim,fun h => (zero i h).elim⟩)
  have ba : Contact.Agree Q d b a := fun i di => ((frame_directional sym).mpr ab i di).symm
  have side := (frame_directional sym).mpr (m.along bv)
  have base := transit_edge ff off ee side eo (stays eo ou) bo (table_agree sym m ee bv ou bo)
  have across := transit_edge ff off de side ea (stays ea az) ba (table_agree sym m de bv az ba)
  have last := transit_edge ff off ee ((frame_directional sym).mpr (m.along xy))
    ea (stays ea az) xa (table_agree sym m ee xy az xa)
  exact transit_join (transit_rev base) (transit_join across (transit_rev last))

end

/-! ## RHUnitRowCover -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a i k p q r s t u w x y z : X}
variable {A B : X → X → Prop}

/-- With a blank first endpoint the original pair projects with the
    very same first endpoint. Cancellation therefore identifies the
    second endpoint with a name on the projecting direction. -/
theorem unitrow_cover (ret : ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t)
    (hit : Q y t) : ∃ e f i, Q e e ∧ Contact.A Q e y ∧ Q f i ∧
      ∀ t, Contact.A Q e t → ¬ Q f t := by
  obtain ⟨o,_,zero,_⟩ := (recenter_split.mp ret).1 y y t hit
  obtain ⟨w,a,blank,link⟩ := (recenter_split.mp ret).1 o y t hit
  let B := fun r s => Origin Q s ∨ (Origin Q r →
    ∃ e f i, Q e e ∧ Contact.A Q e s ∧ Q f i ∧ ∀ u, Contact.A Q e u → ¬ Q f u)
  have same : B o y ↔ B a w := by
    apply link
    intro e ee f i fi off k r s p q ke rs _ eq _ sq
    refine ⟨fun _ => .inr (fun _ => ⟨e,f,i,ee,eq,fi,off⟩),fun _ => .inr ?_⟩
    intro zr
    have er : Contact.A Q e r := .inr (fun ⟨u,_,ru⟩ => zr u ru)
    have step := recenter_local ee (transit_edge fi off ke rs er eq (fun _ _ => Iff.rfl) sq)
    have row := recenter_cancel ret step
    exact ⟨e,f,i,ee,frame_direction.mpr (am_along (frame_direction.mp eq) (am_rev row)),fi,off⟩
  exact ((same.mpr (.inl blank)).resolve_left (fun zy => zy t hit)) zero

/-- Two silent directions suffice once they are transverse and
    the first is a unit. This uses only contact return. -/
theorem unitrow_zero (ret : ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t)
    (ee : Q e e) (fi : Q f i) (off : ∀ a, Contact.A Q e a → ¬ Q f a)
    (left : ∀ a, Contact.A Q e a → ¬ Q x a)
    (right : ∀ a, Contact.A Q f a → ¬ Q x a) : Origin Q x := by
  obtain ⟨o,_,z,_⟩ := (recenter_split.mp ret).1 x e e ee
  have eo : Contact.A Q e o := .inr (fun ⟨a,_,oa⟩ => z a oa)
  have eq {k : X} (no : ∀ a, Contact.A Q k a → ¬ Q x a) : Contact.Agree Q k x o :=
    fun a ka => ⟨fun xa => (no a ka xa).elim,fun oa => (z a oa).elim⟩
  have same : Contact.Agree Q f o x := fun a fa => (eq right a fa).symm
  have step := recenter_local ee (transit_edge fi off ee same eo eo (fun _ _ => Iff.rfl) (eq left))
  exact fun a xa => z a ((recenter_cancel ret step a).mp xa)

end

/-! ## RHUnitRowSymmetry -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a i j k p q s t u v x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

theorem unitrow_detect (back : ∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)
    (ee : Q e e) (xt : Q x t) (ex : Contact.A Q e x) :
    ∃ H G i, Contact.Paired Q H G ∧ H e i ∧ Q i x := by
  obtain ⟨_,_,_,_,all⟩ := back e x ee
  have read := ((all Eq Eq (repeat_paired.mpr (sc_refl Q)) e x rfl rfl).2 x).mp ⟨ex,raw_self⟩
  exact (table_transfer read raw_self).2.2.resolve_left (fun z => z t xt)

/-- First recover symmetry on images of a diagonal name. -/
theorem unitrow_image (back : ∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)
    (ee : Q e e) (p : Contact.Paired Q H G) (ei : H e i) (ix : Q i x) : Q x i := by
  obtain ⟨y,yx⟩ := p.2.1.2.1 x
  obtain ⟨_,_,_,_,all⟩ := back e y ee
  exact (all H G p i x ei yx).1.mpr ((p.2.2 ei yx).mpr ix)

/-- Two detections suffice without symmetry of the input table. -/
theorem unitrow_reach (back : ∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)
    (ee : Q e e) (xt : Q x t) (ex : Contact.A Q e x) :
    ∃ H G, Contact.Paired Q H G ∧ H e x := by
  obtain ⟨_,_,i,p,ei,ix⟩ := unitrow_detect back ee xt ex
  obtain ⟨_,_,j,q,ej,ji⟩ := unitrow_detect back ee ix ((p.1.2.2 ei e).mp (.inl am_refl))
  have xj := (q.1.2.2 ej x).mp (local_incidence ex)
  have row := ge_touch (frame_direction.mp xj) (unitrow_image back ee p ei ix) ji
  exact ⟨_,_,reread_names q,j,ej,am_rev row⟩

theorem unitrow_symmetry (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    ∀ x y, Q x y → Q y x := by
  intro x y xy
  obtain ⟨e,_,_,ee,ex,_⟩ := unitrow_cover h.2 xy
  obtain ⟨_,_,p,hit⟩ := unitrow_reach h.1 ee xy ex
  exact unitrow_image h.1 ee p hit xy

theorem unitrow_orbit (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    ∀ k x t s, Q k t → Q x s → Contact.A Q k x →
      ∃ H G, Contact.Paired Q H G ∧ H k x := by
  intro k x t s kt xs kx
  obtain ⟨e,_,_,ee,ek,_⟩ := unitrow_cover h.2 kt
  obtain ⟨_,_,p,u⟩ := unitrow_reach h.1 ee kt ek
  have ex := local_incidence ((p.1.2.2 u x).mpr (local_incidence kx))
  obtain ⟨_,_,q,v⟩ := unitrow_reach h.1 ee xs ex
  exact ⟨_,_,repeat_paired.mpr (sc_join (rb_shift_back (repeat_paired.mp p))
    (repeat_paired.mp q)),e,u,v⟩

end

/-! ## RHUnitRowReading -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a i j k l p r t u v w x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- Reproduce an entire direction using only its own row. -/
theorem unitrow_run (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) : Contact.Reproduce Q e := by
  apply (raw_reproduce (unitrow_symmetry h) ee).mpr
  intro a
  refine ⟨?_,fun ⟨_,_,_,_,_,_,r⟩ => r.1⟩
  intro ea
  obtain ⟨u,v,l,r,all⟩ := h.1 e a ee
  exact ⟨e,u,u,v,l,r,((all Eq Eq (repeat_paired.mpr (sc_refl Q)) e a rfl rfl).2 a).mp
    ⟨ea,raw_self⟩⟩

theorem unitrow_read (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) (x : X) :
    ∃ a, RawRead Q e e x a := by
  have sym := unitrow_symmetry h
  have run := unitrow_run h ee
  obtain ⟨u,v,l,r,all⟩ := h.1 e x ee
  obtain ⟨a,w⟩ := raw_axis_total sym ee run r.1 l.1
  have read := ((all Eq Eq (repeat_paired.mpr (sc_refl Q)) e x rfl rfl).2 a).mpr w
  exact ⟨a,raw_of_match sym ee run read.1 read.2⟩

/-- Every paired image of a unit row has the same comparison. -/
theorem unitrow_invariant (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e)
    (p : Contact.Paired Q H G) (ei : H e i) (xj : G x j) :
    Contact.Match Q e x i j := by
  obtain ⟨a,r⟩ := unitrow_read h ee x
  obtain ⟨_,_,_,_,all⟩ := h.1 e x ee
  have w := ((all Eq Eq (repeat_paired.mpr (sc_refl Q)) e x rfl rfl).2 a).mp ⟨r.1,r.2.1⟩
  exact raw_chain r.2.1 (raw_flip (((all H G p i j ei xj).2 a).mpr w).2)

/-- A positive cell with its first entry along a given unit
    has the comparison of that unit against itself. -/
theorem unitrow_positive (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e)
    (ex : Contact.A Q e x) (xy : Q x y) : Contact.Match Q x y e e := by
  have sym := unitrow_symmetry h
  obtain ⟨_,_,p,hit⟩ := unitrow_reach h.1 ee xy ex
  obtain ⟨z,zy⟩ := p.2.1.2.1 y
  obtain ⟨a,r⟩ := unitrow_read h ee z
  have ez := (p.2.2 hit zy).mpr xy
  have ea := (r.2.1 Eq Eq (repeat_paired.mpr (sc_refl Q)) e e rfl rfl).mp ez
  have ae := ge_touch (frame_direction.mp r.1) ee (sym _ _ ea)
  have w := reread_rename sym ee (unitrow_run h ee) r (am_rev ae)
  exact raw_chain (raw_flip (unitrow_invariant h ee p hit zy)) w.2.1

theorem unitrow_decide (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) (x : X) : Q e x ∨ ¬ Q e x := by
  have sym := unitrow_symmetry h
  obtain ⟨a,r⟩ := unitrow_read h ee x
  have eq := r.2.1 Eq Eq (repeat_paired.mpr (sc_refl Q)) e e rfl rfl
  rcases r.1 with ae|off
  · exact .inl (eq.mpr (sym _ _ ((ae e).mpr ee)))
  exact .inr (fun ex => off ⟨e,ee,sym _ _ (eq.mp ex)⟩)

end

/-! ## RHUnitRowDiagonal -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a i j k p t u v x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- Two positive cells in the same column agree. A test preserves
    the direction of its input, so a positive output forces the
    whole original row. -/
theorem unitrow_column (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (et : Q e t) (kt : Q k t) :
    Contact.Match Q e t k t := by
  have sym := unitrow_symmetry h
  apply raw_transpose sym
  apply (reread_agree sym (unitrow_orbit h) t e e k (sym _ _ et)).mpr
  intro z tz
  exact ⟨fun ez => sym _ _ ((ge_touch (frame_direction.mp tz) (sym _ _ et)
    (sym _ _ ez) k).mp (sym _ _ kt)), fun kz => sym _ _ ((ge_touch
    (frame_direction.mp tz) (sym _ _ kt) (sym _ _ kz) e).mp (sym _ _ et))⟩

theorem unitrow_shared (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) (kk : Q k k)
    (et : Q e t) (kt : Q k t) : Contact.Match Q e e k k :=
  raw_chain (raw_flip (unitrow_positive h ee (.inl am_refl) et))
    (raw_chain (unitrow_column h et kt) (unitrow_positive h kk (.inl am_refl) kt))

/-- A failed test of the second unit would exclude every shared
    contact. That puts the second unit on the first direction,
    where agreement already follows from the row test. -/
theorem unitrow_pin (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) (kk : Q k k)
    (p : Contact.Paired Q H G) (ei : H e i) (kj : H k j) (ie : Q i e) : Q j k := by
  have sym := unitrow_symmetry h
  rcases unitrow_decide h kk j with kj'|miss
  · exact sym _ _ kj'
  have ek : Contact.A Q e k :=
    .inr (fun ⟨t,et,kt⟩ => miss (sym _ _
      ((unitrow_shared h ee kk et kt H G p i j ei kj).mp ie)))
  exact (unitrow_positive h ee ek kk H G p j i kj ei).mpr ie

theorem unitrow_diagonal (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) (kk : Q k k) :
    Contact.Match Q e e k k :=
  fun _ _ p _ _ ei kj => ⟨unitrow_pin h ee kk p ei kj,unitrow_pin h kk ee p kj ei⟩

/-- One comparison for every original positive entry. -/
theorem unitrow_contact (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) (xy : Q x y) :
    Contact.Match Q x y e e := by
  obtain ⟨k,_,_,kk,kx,_⟩ := unitrow_cover h.2 xy
  exact raw_chain (unitrow_positive h kk kx xy) (unitrow_diagonal h kk ee)

end

/-! ## RHUnitRowTotal -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a d i j k m p q r t u v x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- Read a point on a unit direction containing the live reference.
    A blank value gives silence along the entire reference direction. -/
theorem unitrow_visible (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (kt : Q k t) (x : X) :
    (∃ i, Q x i) ∨ ∀ i, Contact.A Q k i → ¬ Q x i := by
  have sym := unitrow_symmetry h
  obtain ⟨e,_,_,ee,ek,_⟩ := unitrow_cover h.2 kt
  obtain ⟨_,_,p,hit⟩ := unitrow_reach h.1 ee kt ek
  obtain ⟨a,r⟩ := unitrow_read h ee x
  rcases r.2.2 with z|⟨_,_,i,_,_,ix⟩
  · have silent := (reread_blank sym (unitrow_orbit h) e e x a ee r).mp z
    exact .inr (fun i ki => silent i
      (local_incidence ((p.1.2.2 hit i).mpr (local_incidence ki))))
  exact .inl ⟨i,sym _ _ ix⟩

theorem unitrow_cases (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (hit : Q y t) (x : X) :
    Origin Q x ∨ ∃ i, Q x i := by
  obtain ⟨_,_,_,ee,_,fi,off⟩ := unitrow_cover h.2 hit
  rcases unitrow_visible h ee x with live|left
  · exact .inr live
  rcases unitrow_visible h fi x with live|right
  · exact .inr live
  exact .inl (unitrow_zero h.2 ee fi off left right)

/-- Move a single detected cell to any unit. -/
theorem unitrow_move (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e)
    (p : Contact.Paired Q H G) (xi : H x i) (iy : Q i y) :
    ∃ a, RawRead Q e x y a := by
  have sym := unitrow_symmetry h
  obtain ⟨j,ej⟩ := p.1.1 e
  obtain ⟨d,ed⟩ := p.2.1.1 e
  have comp := raw_chain (unitrow_contact h ee iy)
    (raw_flip (unitrow_contact h ee ((p.2.2 ej ed).mp ee)))
  have m := raw_transpose sym (raw_second (raw_transpose sym comp)
    (sc_swap sym (repeat_paired.mp p)) xi ej)
  exact ⟨d,(p.2.1.2.2 ed e).mp (.inl am_refl),m,.inr ⟨_,_,i,p,xi,iy⟩⟩

/-- Totality at every cell follows from the unit rows. -/
theorem unitrow_total (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) :
    ∀ x y, ∃ a, RawRead Q e x y a := by
  have sym := unitrow_symmetry h
  intro x y
  rcases unitrow_cases h ee x with z|⟨t,xt⟩
  · have m := (reread_null (a:=y) (e:=x) sym z z).2.1
    exact ⟨x,.inr (fun ⟨i,_,xi⟩ => z i xi),raw_chain (raw_transpose sym m)
      (reread_null (a:=x) (e:=e) sym z z).2.1,.inl z⟩
  obtain ⟨k,_,_,kk,kx,_⟩ := unitrow_cover h.2 xt
  obtain ⟨_,_,p,kx'⟩ := unitrow_reach h.1 kk xt kx
  obtain ⟨z,zy⟩ := p.2.1.2.1 y
  obtain ⟨a,r⟩ := unitrow_read h kk z
  have read := table_transfer r (raw_chain (raw_flip (unitrow_invariant h kk p kx' zy)) r.2.1)
  rcases read.2.2 with blank|⟨_,_,_,q,xi,iy⟩
  · exact ⟨a,(reread_null (e:=e) (a:=e) sym blank blank).1,
      raw_chain read.2.1 (reread_null (a:=k) (e:=e) sym blank blank).2.1,.inl blank⟩
  exact unitrow_move h ee q xi iy

end

/-! ## RHWeaveProduct -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e a b i k l r s t u x z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Interchange both slots of a path. -/
theorem weave_swap (h : SharedContact Q e a x u) : SharedContact Q a e u x := by
  obtain ⟨xu,t,s,et,xt,ts,as',us⟩ := h
  exact ⟨local_incidence xu,s,t,as',us,local_incidence ts,et,xt⟩

theorem weave_transpose (h : ContactPath Q e a x u) : ContactPath Q a e u x := by
  refine ⟨fun k => (h.1 k).symm,?_⟩
  rcases h.2 with ⟨zx,zu⟩|⟨z,b,l,r⟩
  · exact .inl ⟨zu,zx⟩
  exact .inr ⟨b,z,weave_swap l,weave_swap r⟩

/-- Any path naming a multiplier supplies a companion path. -/
theorem weave_partner (ee : Q e e)
    (pairs : ∀ k a t i, Q k t → Q a i → Contact.A Q k a →
      ∃ b, Contact.Paired Q (ContactPath Q k a) (ContactPath Q k b))
    (ea : ContactPath Q e a e a) :
    ∃ b, Contact.Paired Q (ContactPath Q e a) (ContactPath Q e b) := by
  obtain ⟨i,ai⟩ := single_live ea ee
  exact pairs _ _ _ _ ee ai ((ea.1 e).mp (.inl am_refl))

end

/-! ## RHWeaveRoutes -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e a b i j k l p q r s t u v w x y : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Run a live path from its other end. -/
theorem weave_reverse (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (ei : Q e i) (aj : Q a j) (ea : Contact.A Q e a)
    (xt : Q x t) (path : ContactPath Q e a x u) : ContactPath Q x u e a := by
  rcases path.2 with ⟨blank,_⟩|⟨p,q,l,r⟩
  · exact (blank t xt).elim
  exact ⟨single_path_dir flat ei aj ea,.inr ⟨p,q,normalize_flip r l.1,normalize_flip l ea⟩⟩

/-- Carry a third row through the same pair of occupied columns. -/
theorem weave_edge (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (eb : Contact.A Q e b) (bi : Q b i) (h : SharedContact Q e a x u) :
    ∃ v j, Q v j ∧ SharedContact Q e b x v ∧ SharedContact Q a b u v := by
  obtain ⟨xu,t,s,et,xt,ts,as',us⟩ := h
  obtain ⟨j,tj,bj⟩ := reg _ _ _ _ et bi eb
  obtain ⟨v,xv,jv⟩ := reg _ _ _ _ (sym _ _ xt) (sym _ _ bj) tj
  have sj := (flat _ _ _ _ (sym _ _ et) (sym _ _ as') ts j).mp tj
  have uv := (flat _ _ _ _ xt us xu v).mp xv
  have vj := sym _ _ jv
  exact ⟨v,j,vj,⟨xv,t,j,et,xt,tj,bj,vj⟩,⟨uv,s,j,as',us,sj,bj,vj⟩⟩

/-- A prescribed starting image can be carried on the given
    route. This does not require two different routes to agree. -/
theorem weave_route (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (eb : Contact.A Q e b) (bi : Q b i) (xt : Q x t) (path : ContactPath Q e a x u) :
    ∃ v j, Q v j ∧ ContactPath Q e b x v ∧ ContactPath Q a b u v := by
  obtain ⟨s,us⟩ := single_live path xt
  rcases path.2 with ⟨blank,_⟩|⟨p,q,l,r⟩
  · exact (blank t xt).elim
  obtain ⟨w,k,wk,xw,yw⟩ := weave_edge sym flat reg eb bi l
  obtain ⟨v,j,vj,xv,uv⟩ := weave_edge sym flat reg xw.1 wk r
  exact ⟨v,j,vj,⟨single_path_dir flat xt vj xv.1,.inr ⟨p,w,xw,xv⟩⟩,
    ⟨single_path_dir flat us vj uv.1,.inr ⟨q,w,yw,uv⟩⟩⟩

/-- Conversely prescribe the image at the other end. -/
theorem weave_lift (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (ei : Q e i) (aj : Q a j) (ea : Contact.A Q e a)
    (xt : Q x t) (vs : Q v s) (xv : Contact.A Q x v) (path : ContactPath Q e a x u) :
    ∃ b l, Contact.A Q e b ∧ Q b l ∧ ContactPath Q e b x v ∧ ContactPath Q a b u v := by
  obtain ⟨k,uk⟩ := single_live path xt
  have uv := (flat _ _ _ _ xt uk ((path.1 x).mp (.inl am_refl)) v).mp xv
  have rev := weave_reverse flat ei aj ea xt path
  obtain ⟨b,l,bl,eb,ab⟩ := weave_route sym flat reg xv vs ei rev
  exact ⟨b,l,(eb.1 e).mp (.inl am_refl),bl,
    weave_reverse flat xt vs xv ei eb,weave_reverse flat uk vs uv aj ab⟩

/-- The route matching a point to itself is available at any live
    reference. Its image under a changed reference is also forced. -/
theorem weave_id (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u)
    (ei : Q e i) (x : X) : ContactPath Q e e x x := by
  obtain ⟨_,path⟩ := cover _ _ _ _ ei ei (.inl am_refl) x
  exact incidence_lift (repeat_paired.mpr (sc_refl Q)) rfl rfl path

theorem weave_mark (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (ei : Q e i) (aj : Q a j) (ea : Contact.A Q e a) : ContactPath Q e a e a := by
  obtain ⟨r,ir,ar'⟩ := reg _ _ _ _ ei aj ea
  have h : SharedContact Q e a e a := ⟨ea,i,r,ei,ei,ir,ar',ar'⟩
  exact ⟨single_path_dir flat ei aj ea,.inr ⟨e,a,h,h⟩⟩

end

/-! ## RHRereadPaths -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k l p q r s t u v w x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- Separate the consequences of return from the hypotheses on
    incidence, comparison invariance and composition of readings. -/
theorem reread_recover (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ x a, RawRead Q e x x a → (Origin Q a ↔ Origin Q x)) ∧
    (∀ k t x y, Q k t → (Contact.Agree Q k x y ↔
      ∀ a, RawRead Q e k x a ↔ RawRead Q e k y a)) ∧
    ∀ k t x, Q k t → (Contact.A Q k x ↔ Origin Q x ∨
      ∃ H G u, Contact.Paired Q H G ∧ H k u ∧ H u x) := by
  obtain ⟨cells,fixed,quiet⟩ := h
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  have orbit := reread_orbit cells quiet
  have total := ((raw_whole sym ee).mp whole).2
  have blank := reread_blank (e:=e) sym orbit
  have point := (reread_point cells quiet).1.mp fixed
  exact ⟨sym,ee,point,reread_resolve sym total blank (reread_cases sym total blank fixed),
    reread_columns orbit,reread_definite sym blank point,(reread_directions cells).1.mp quiet,
    reread_axis cells quiet fixed⟩

theorem reread_path_pair (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (orbit : ∀ k x t s, Q k t → Q x s → Contact.A Q k x →
      ∃ H G, Contact.Paired Q H G ∧ H k x) :
    ∀ k a t i, Q k t → Q a i → Contact.A Q k a →
      ∃ b, Contact.Paired Q (ContactPath Q k a) (ContactPath Q k b) := by
  intro k a t i kt ai ka
  obtain ⟨_,_,p,h⟩ := orbit k a t i kt ai ka
  obtain ⟨b,kb⟩ := p.2.1.1 k
  exact ⟨b,incidence_pair sym (weave_id cover kt) p h kb⟩

theorem reread_product (id : ∀ x, ContactPath Q e e x x)
    (axis : ∀ k t x, Q k t → (Contact.A Q k x ↔ Origin Q x ∨
      ∃ H G u, Contact.Paired Q H G ∧ H k u ∧ H u x)) (ee : Q e e) :
    ∀ y, Contact.A Q e y → ∃ a, PathMul Q e a a y := by
  intro y ey
  rcases (axis e e y ee).mp ey with zy|⟨_,_,a,p,ea,ay⟩
  · exact ⟨y,.inl ⟨zy,zy⟩⟩
  exact ⟨a,.inr ⟨incidence_lift p ea ea (id e),incidence_lift p ea ay (id a)⟩⟩

/-- This step puts the global square on the existing point paths.
    It does not use commutation or preservation of comparison values
    under paired changes. -/
theorem reread_paths (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) ∧
    (∀ y, Contact.A Q e y → ∃ a, PathMul Q e a a y) ∧
    ∀ k a t i, Q k t → Q a i → Contact.A Q k a →
      ∃ b, Contact.Paired Q (ContactPath Q k a) (ContactPath Q k b) := by
  obtain ⟨cells,fixed,quiet,split,eq,law⟩ := h
  obtain ⟨sym,ee,point,resolve,carry,_,_,axis⟩ := reread_recover (Q:=Q) (e:=e) ⟨cells,fixed,quiet⟩
  obtain ⟨o,zero⟩ := single_blank split resolve eq
  have target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v :=
    fun _ _ => report_internal fixed resolve
  have flat := pivot_flat sym carry
  have reg := pivot_transfer carry
  have bad := single_missing sym flat reg target split resolve zero ee law eq
  have span := reach_bridge sym flat reg target bad resolve zero ee law eq
  have cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u :=
    fun _ _ _ _ ai bj ab => reach_total sym flat reg (reach_cases point resolve) span ab ai bj
  exact ⟨cover,reread_product (weave_id cover ee) axis ee,
    reread_path_pair sym cover (reread_orbit cells quiet)⟩

theorem reread_exchange (ee : Q e e) (comm : hs_pair_order Q)
    (pairs : ∀ k a t i, Q k t → Q a i → Contact.A Q k a →
      ∃ b, Contact.Paired Q (ContactPath Q k a) (ContactPath Q k b)) :
    ∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e := by
  intro a b x u w z ea eb xu ue xw wz
  obtain ⟨_,p⟩ := weave_partner ee pairs ea
  obtain ⟨_,q⟩ := weave_partner ee pairs eb
  exact (comm (repeat_paired.mp p) (repeat_paired.mp q) xu ue xw wz e).mp ee

end

/-! ## RHFinishStep -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k p q s t u v x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- A single contact at the final evaluation, restricted to a
    blank second reading, already supplies all the displacements.
    The second direction can be any live perpendicular direction. -/
theorem finish_small (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a u y, Q k e → CrossReading Q e f d e a u → Contact.Agree Q e y u →
      (∀ b, Contact.A Q f b → ¬ Q y b) → (Q k y ↔ Q e u)) :
    (∃ o, Origin Q o) ∧
    (∃ f s, (∀ t, Contact.A Q e t → ¬ Q f t) ∧ Q f s) ∧
    ∀ f s, (∀ t, Contact.A Q e t → ¬ Q f t) → Q f s →
      (∃ d, Q d e ∧ Q d f) ∧
      (∀ a b, Contact.A Q e a → Contact.A Q f b →
        ∃ x, Contact.Agree Q e x a ∧ Contact.Agree Q f x b) ∧
      (∀ d, Q d e → Q d f → ∀ x, ∃ y, LocalAnchor Q e f d x y) ∧
      ∀ x, ∃ y, LocalStep Q e f x y := by
  obtain ⟨cells,fixed,quiet,split,eq,law⟩ := h
  obtain ⟨sym,ee,point,resolve,carry,_⟩ := reread_recover (Q:=Q) (e:=e) ⟨cells,fixed,quiet⟩
  obtain ⟨o,zero⟩ := single_blank split resolve eq
  have target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v :=
    fun _ _ => report_internal fixed resolve
  have flat := pivot_flat sym carry
  have reg := pivot_transfer carry
  obtain ⟨i,j,ij,same⟩ := eq e o
  have perp (t : X) (et : Contact.A Q e t) (it : Q i t) :=
    reach_quiet sym flat reg ee (fun b ib eb => zero b ((same b ib).mp eb))
      et (.inl am_refl) (sym _ _ it)
  refine ⟨⟨o,zero⟩,⟨i,j,perp,ij⟩,?_⟩
  intro f s silent fs
  have vis := fun x t (xt : Q x t) =>
    finish_double sym flat reg target split resolve zero ee law eq silent fs xt
  have cross := fun a b (ea : Contact.A Q e a) (fb : Contact.A Q f b) =>
    finish_cross sym flat reg target resolve (reach_cases point resolve) eq silent ee fs vis ea fb
  obtain ⟨d,ed,fd⟩ := finish_joint sym flat reg resolve eq ee fs vis
    (.inl am_refl) (.inl am_refl) ee fs
  have de := sym _ _ ed
  have df := sym _ _ fd
  have anchor := fun d (de : Q d e) (df : Q d f) =>
    finish_anchor sym flat reg target resolve cross ee de df
  refine ⟨⟨d,de,df⟩,cross,anchor,?_⟩
  intro x
  obtain ⟨y,hy⟩ := anchor d de df x
  exact ⟨y,d,de,df,hy⟩

/-- The step uses neither the order of the two unit readings
    nor the full two-way composition condition. -/
theorem finish_step (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q) :
    (∃ o, Origin Q o) ∧
    (∃ f s, (∀ t, Contact.A Q e t → ¬ Q f t) ∧ Q f s) ∧
    ∀ f s, (∀ t, Contact.A Q e t → ¬ Q f t) → Q f s →
      (∃ d, Q d e ∧ Q d f) ∧
      (∀ a b, Contact.A Q e a → Contact.A Q f b →
        ∃ x, Contact.Agree Q e x a ∧ Contact.Agree Q f x b) ∧
      (∀ d, Q d e → Q d f → ∀ x, ∃ y, LocalAnchor Q e f d x y) ∧
      ∀ x, ∃ y, LocalStep Q e f x y := by
  obtain ⟨cells,fixed,quiet,split,eq,test⟩ := h
  obtain ⟨sym,_,_,_,carry,_⟩ := reread_recover (Q:=Q) (e:=e) ⟨cells,fixed,quiet⟩
  exact finish_small (Q:=Q) (e:=e) ⟨cells,fixed,quiet,split,eq,
    finish_weak cells (finish_tag cells quiet) sym (pivot_flat sym carry) (pivot_transfer carry) test⟩

/-- The comparison test and equality of sets of outputs are
    equivalent before invoking the order at the unit. -/
theorem finish_translation (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)) :
    (∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q) ↔
    (∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) := by
  obtain ⟨cells,fixed,quiet,split,eq⟩ := h
  obtain ⟨sym,ee,_,resolve,carry,_⟩ := reread_recover (Q:=Q) (e:=e) ⟨cells,fixed,quiet⟩
  obtain ⟨o,zero⟩ := single_blank split resolve eq
  have target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v :=
    fun _ _ => report_internal fixed resolve
  have flat := pivot_flat sym carry
  have reg := pivot_transfer carry
  have whole := (self_return_iff.mp cells).2.2
  have tag := finish_tag cells quiet
  refine ⟨?_,finish_back sym flat reg resolve target zero ee whole tag⟩
  intro test
  have weak := finish_weak cells tag sym flat reg test
  have compare := finish_compare sym flat reg target split resolve zero ee tag weak test
    ((raw_whole sym ee).mp whole).1
  have all := (finish_step (Q:=Q) (e:=e) ⟨cells,fixed,quiet,split,eq,test⟩).2.2
  intro f d perp de df
  have cross := (all f d perp (sym _ _ df)).2.1
  exact finish_complete sym flat reg resolve cross de df (compare f d perp de df)

end

/-! ## RHTableReturn -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e a b i j k m n p q r t u v x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- A detected comparison at the mark has a name at every live
    reference. Pull back two positive entries under the same test. -/
theorem table_read (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)) (kt : Q k t) (x y : X) :
    ∃ a, RawRead Q k x y a := by
  obtain ⟨cells,fixed,quiet⟩ := h
  obtain ⟨sym,ee,_,resolve,_⟩ := reread_recover (Q:=Q) (e:=e) ⟨cells,fixed,quiet⟩
  have whole := (self_return_iff.mp cells).2.2
  obtain ⟨a,r⟩ := ((raw_whole sym ee).mp whole).2 x y
  rcases r.2.2 with z|⟨H,G,i,p,xi,iy⟩
  · exact ⟨a,(reread_null (e:=k) (a:=k) sym z z).1,
      raw_chain r.2.1 (reread_null (e:=k) (a:=e) sym z z).2.1,.inl z⟩
  obtain ⟨j,kj⟩ := p.1.1 k
  obtain ⟨b,tb⟩ := p.2.1.1 t
  obtain ⟨u,ju,hit⟩ := report_internal fixed resolve ((p.2.2 kj tb).mp kt)
  have ku := local_incidence ((p.1.2.2 kj u).mpr (local_incidence ju))
  have m := raw_chain ((raw_contact sym ee whole i y).mp iy).2.1
    (raw_flip ((raw_contact sym ee whole j u).mp hit).2.1)
  exact ⟨u,ku,raw_transpose sym (raw_second (raw_transpose sym m)
    (sc_swap sym (repeat_paired.mp p)) xi kj),.inr ⟨H,G,i,p,xi,iy⟩⟩

/-- An aligned name is reported by the cell carrying that name. -/
theorem table_named (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)) (kt : Q k t) (ka : Contact.A Q k a) :
    RawRead Q k k a a := by
  obtain ⟨cells,fixed,quiet⟩ := h
  obtain ⟨sym,_,point,resolve,carry,_⟩ := reread_recover (Q:=Q) (e:=e) ⟨cells,fixed,quiet⟩
  refine ⟨ka,raw_self,?_⟩
  rcases reach_cases point resolve a with za|⟨i,ai⟩
  · exact .inl za
  obtain ⟨j,aj,hit⟩ := report_internal fixed resolve ai
  have kj := (pivot_flat sym carry k a t i kt ai ka j).mpr aj
  obtain ⟨_,_,p,r⟩ := reread_orbit cells quiet k j t a kt (sym _ _ hit) kj
  exact .inr ⟨_,_,j,p,r,sym _ _ hit⟩

/-- The two opposite readings can always begin at the chosen
    reference, even if it does not contact itself. -/
theorem table_opposite (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)) (kt : Q k t) (ka : Contact.A Q k a) :
    ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧ Contact.Match Q v u k a := by
  obtain ⟨cells,fixed,quiet⟩ := h
  have sym := (self_return_iff.mp cells).1
  rcases (reread_axis cells quiet fixed k t a kt).mp ka with za|⟨H,G,u,p,ku,ua⟩
  · have r : RawRead Q k k a a := reread_null sym za za
    have m := raw_transpose sym (reread_null (e:=a) (a:=k) sym za za).2.1
    have n := (reread_null (e:=k) (a:=a) sym za za).2.1
    exact ⟨a,a,r,⟨ka,raw_chain m n,.inl za⟩,n⟩
  have old := And.intro cells (And.intro fixed quiet)
  obtain ⟨v,r⟩ := table_read old kt u k
  have m := raw_flip (raw_transpose sym r.2.1)
  exact ⟨u,v,table_named old kt ((p.1.2.2 ku k).mp (.inl am_refl)),r,
    raw_second m (rb_shift_back (sc_swap sym (repeat_paired.mp p))) ku ua⟩

theorem table_return :
    (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ↔
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) := by
  refine ⟨table_recover,?_⟩
  rintro ⟨cells,fixed,quiet,order⟩ k x y live
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  obtain ⟨t,kt⟩ := live.elim (fun h => h.symm ▸ (show ∃ t, Q e t from ⟨e,ee⟩)) (fun h => h)
  have old := And.intro cells (And.intro fixed quiet)
  obtain ⟨a,r⟩ := table_read old kt x y
  obtain ⟨u,v,ku,uv,vu⟩ := table_opposite old kt r.1
  have m := raw_chain r.2.1 (raw_flip vu)
  have unit := m Eq Eq (repeat_paired.mpr (sc_refl Q)) x v rfl rfl
  refine ⟨u,v,ku,uv,(Iff.intro (sym y x) (sym x y)).trans
    (unit.trans (raw_contact sym ee whole v u)),?_⟩
  intro H G p i j b xi yj
  have inv := reread_invariant.mp ((reread_transpose cells).mp order) H G p x y i j xi yj
  have back := raw_chain (raw_flip m) inv
  exact ⟨fun h => table_transfer (table_named old kt h.1) (raw_chain back h.2),
    fun h => ⟨h.1,raw_chain (raw_flip back) h.2.1⟩⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import NativeJointSignedFamily

/-! One generator acts on the direction and on every finite row. The new
frame recomputes the same generator, whose square is point negation. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeJointSigned
open NativeCompletedPointGeometry
open NativeCauchyScalars (star)
open NativeSelection (act act_formula companion_by_frame)
open NativeCompletedDatumBridge (scalarOps)
variable {I : Type} {face : Bool}

def direction (s : Input face I) : Point := s.val.2.2.1
def phase (s : Input face I) : Scalar := s.val.2.1
def partner (s : Input face I) : Point := phaseCompanion (phase s) (direction s)
def action (s : Input face I) : Point → Point := act (direction s) (partner s)

theorem direction_unit (s : Input face I) : pointNorm (direction s)=1 := s.property.2.2.2
theorem phase_unit (s : Input face I) : PhaseUnit (phase s) := s.property.2.2.1
theorem partner_unit (s : Input face I) : pointNorm (partner s)=1 :=
  (phaseCompanion_norm _ (phase_unit s) _).trans (direction_unit s)
theorem partner_orthogonal (s : Input face I) : pairing (direction s) (partner s)=0 :=
  phaseCompanion_orthogonal _ _

theorem fields (s : Input face I) :
    NativeJointGenericSentence.Fields scalarOps face s.val
      (canonical face,(successor s).val) (partner s) := by
  obtain ⟨_,_,v,hv,h⟩ := (relation_iff s (canonical face,(successor s).val)).mpr rfl
  have he : v=partner s := companion_eq s.val v (direction_unit s) hv
  exact he ▸ h

theorem phase_next (s : Input face I) : phase (successor s)=phase s := (fields s).2.2.1

theorem direction_next (s : Input face I) :
    direction (successor s)=action s (direction s) := (fields s).2.2.2.1

theorem neg_neg (x : Point) : pointNeg (pointNeg x)=x := pointGroup.neg_neg x

theorem direction_next_partner (s : Input face I) :
    direction (successor s)=pointNeg (partner s) := by
  rw [direction_next]
  have he : pointNeg (action s (direction s))=partner s :=
    NativeSelection.own_anchor _ (direction_unit s) (phase s)
  exact (neg_neg _).symm.trans (congrArg pointNeg he)

theorem partner_next (s : Input face I) : partner (successor s)=direction s := by
  unfold partner
  rw [phase_next,direction_next_partner]
  have hneg (d : Scalar) (x : Point) : phaseCompanion d (pointNeg x)=pointNeg (phaseCompanion d x) := by
    apply Prod.ext <;> simp only [phaseCompanion,pointNeg,star_neg] <;> grind only
  rw [hneg,partner,phaseCompanion_square _ (phase_unit s),neg_neg]

theorem action_next (s : Input face I) : action (successor s)=action s := by
  funext x
  rw [action,direction_next_partner,partner_next,action,act_formula,act_formula]
  apply Prod.ext <;> simp only [pairing,pointNeg,star_neg] <;> grind only

theorem equal_of_frame (s : Input face I) (x y : Point)
    (h1 : pairing (direction s) x=pairing (direction s) y)
    (h2 : pairing (partner s) x=pairing (partner s) y) : x=y := by
  let z := pointAdd x (pointNeg y)
  have hzero (u : Point) (h : pairing u x=pairing u y) : pairing u z=0 := by
    simp only [z,pointAdd,pointNeg,pairing] at h ⊢
    grind only
  have hz : pointNorm z=0 := by
    rw [pointNorm,resolve_pairing _ _ (direction_unit s) (phase_unit s)]
    change star (pairing (direction s) z)*pairing (direction s) z +
      star (pairing (partner s) z)*pairing (partner s) z=0
    rw [hzero _ h1,hzero _ h2]
    grind only
  have he := NativeCompletedDatumBridge.point_anisotropy z hz
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  apply Prod.ext <;> simp only [z,pointAdd,pointNeg,origin] at hx hy ⊢ <;> grind only

theorem action_square (s : Input face I) (x : Point) :
    action s (action s x)=pointNeg x := by
  have hc (z : Point) : pairing (direction s) (action s z)=pairing (partner s) z ∧
      pairing (partner s) (action s z)= -pairing (direction s) z :=
    action_components _ _ z (direction_unit s) (partner_unit s) (partner_orthogonal s)
  have hn (u : Point) : pairing u (pointNeg x)= -pairing u x := by
    simp only [pairing,pointNeg]; grind only
  apply equal_of_frame s
  · rw [(hc _).1,(hc _).2,hn]
  · rw [(hc _).2,(hc _).1,hn]

theorem action_four (s : Input face I) (x : Point) :
    action s (action s (action s (action s x)))=x := by
  rw [action_square,action_square,neg_neg]

abbrev NRow := Scalar × Point

def move (s : Input face I) (r : NRow) : NRow := (r.1,action s r.2)

theorem move_next (s : Input face I) : move (successor s)=move s := by
  funext r
  rw [move,move,action_next]

theorem move_four (s : Input face I) (r : NRow) :
    move s (move s (move s (move s r)))=r := by
  simp only [move,action_four]

def rows (face : Bool) (rs : List NRow) : Point → Scalar :=
  NativeJointGenericSentence.rowsSection (Index := Unit) scalarOps face rs

def content (s : Input face I) (i : I) : Point → Scalar := s.val.2.2.2 i

theorem content_next (s : Input face I) (i : I) (rs : List NRow)
    (h : content s i=rows face rs) :
    content (successor s) i=rows face (rs.map (move s)) := by
  have hc := (fields s).2.2.2.2 i rs h
  refine hc.trans ?_
  funext z
  change NativeJointGenericSentence.movedRowsSection (Index := Unit) scalarOps
    face (direction s) (partner s) rs z = _
  clear hc h
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    exact congrArg (NativeCauchyScalars.add
      (NativeCauchyScalars.mul r.1 (canonical face z (action s r.2)))) ih

theorem content_four (s : Input face I) (i : I) :
    content (successor (successor (successor (successor s)))) i=content s i := by
  obtain ⟨rs,hr⟩ := s.property.1 i
  have h1 := content_next s i rs hr
  have h2 := content_next _ i _ h1
  have h3 := content_next _ i _ h2
  have h4 := content_next _ i _ h3
  have hm (rs : List NRow) : (((rs.map (move s)).map (move s)).map (move s)).map (move s)=rs := by
    induction rs with
    | nil => rfl
    | cons r rs ih => rw [List.map_cons,List.map_cons,List.map_cons,List.map_cons,move_four,ih]
  simp only [move_next] at h4
  exact (h4.trans (congrArg (rows face) (hm rs))).trans hr.symm

theorem successor_four (s : Input face I) :
    successor (successor (successor (successor s)))=s := by
  apply Subtype.ext
  refine Prod.ext (((successor (successor (successor (successor s)))).property.2.1).trans
    s.property.2.1.symm) (Prod.ext ?_ (Prod.ext ?_ (funext (content_four s))))
  · change phase (successor (successor (successor (successor s))))=phase s
    rw [phase_next,phase_next,phase_next,phase_next]
  · change direction (successor (successor (successor (successor s))))=direction s
    simp only [direction_next,action_next,action_four]

end Concise.NativeJointSigned

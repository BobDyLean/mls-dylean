/-
  Port of the MAC section of `DY.Core.Bytes`.
-/

module

public import DY.Bytes
public import DY.Trace
public import DY.Misc.Instances
public import DySlop.EquationalTheories.Common

open DY

namespace DySlop.Mac

public
class CanMac (Bytes: Type u) where
  /-- Port of `mac_compute`. -/
  macCompute: (key: Bytes) → (msg: Bytes) → Bytes
  /-- Port of `mac_verify`. -/
  macVerify: (key: Bytes) → (msg: Bytes) → (tag: Bytes) → Bool

export CanMac (macCompute)
export CanMac (macVerify)

section Constructors

namespace Mac

/-- Port of `Mac`. -/
public
structure BytesPart.Functor (Bytes: Type) where
  key: Bytes
  msg: Bytes

public
instance: ALaCarte.FunctorSizeOf BytesPart.Functor where
  sizeOf | {key, msg} => sizeOf key + sizeOf msg

public
instance: ALaCarte.Representable BytesPart.Functor where
  CtorId := Unit
  ctors | () => { Data := Unit, nRec := 2 }

  toRepr | {key, msg} => {
    id := ()
    data := ()
    as := #v[key, msg]
  }
  fromRepr
  | {id, data, as} =>
    let key := as[0]
    let msg := as[1]
    { key, msg }
  fromRepr_toRepr | {key, msg} => by rfl
  toRepr_fromRepr
  | {id, data, as} => by
    simp_all <;> grind
  sizeOf_eq | {key, msg} => by simp +arith [ALaCarte.FunctorSizeOf.sizeOf]

public instance: ALaCarte.RepresentableDecidableEq BytesPart.Functor where
public instance: ALaCarte.RepresentableOrd BytesPart.Functor where
public instance: Bytes.Part BytesPart.Functor where

public
def BytesPart.length [Bytes.Def]: Bytes.length.Part BytesPart.Functor :=
  fun _ _ =>
    32

end Mac

combine% part Bytes, Bytes.length from
  Mac

variable [Bytes.Def] [Bytes has% DySlop.Mac]

public
abbrev Mac.BytesPart.Functor.pack (x: Mac.BytesPart.Functor Bytes) := BytesView.pack x

public
instance: CanMac Bytes where
  macCompute key msg :=
    ({key, msg}: Mac.BytesPart.Functor Bytes).pack

  macVerify key msg tag :=
    match tag.view? Mac.BytesPart.Functor with
    | some { key := key', msg := msg' } =>
      key = key' && msg = msg'
    | none => false

/-- Port of `mac_verify_auth`. -/
public
theorem mac_verify_auth
  (key msg: Bytes)
  : macVerify key msg (macCompute key msg) = true
:= by
  simp only [macVerify, macCompute]
  grind

@[simp]
public
theorem length_macCompute
  [Bytes.length.Def] [Bytes.length has% DySlop.Mac]
  (key msg: Bytes)
  : Bytes.length (macCompute key msg) = 32
:= by
  simp only [macCompute]
  grind [Mac.BytesPart.length]

end Constructors

section AttackerKnowledge

public
def macCompute.attackerKnows [Bytes.Def] [Bytes has% DySlop.Mac]: Bytes.AttackerKnows.Part BytesPart.Functor where
  Pred p out :=
    ∃ key msg,
      out = macCompute key msg ∧
      p key ∧
      p msg

combine% part Bytes.AttackerKnows +merge from
  macCompute

variable [Bytes.Def] [Bytes has% DySlop.Mac]
variable [ExecTrace.Def] [Trace.BaseAttackerKnows.Def]
variable [Bytes.AttackerKnows.Def] [Bytes.AttackerKnows has% DySlop.Mac]

public
theorem attackerKnows_macCompute
  (key msg: Bytes) (tr: ExecTrace)
  : key.AttackerKnows tr →
    msg.AttackerKnows tr →
    (macCompute key msg).AttackerKnows tr
:= by
  intro h_key h_msg
  apply Bytes.AttackerKnows.of_operation macCompute.attackerKnows
  simp only [macCompute.attackerKnows]
  grind

end AttackerKnowledge

section Invariants

section Definition

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def]

/--
  Port of `mac_crypto_predicate`.
  DY* requires `MacKey? key_usage`; here, the predicate is defined on all usages.
-/
public
class MacPred where
  Pred: [Bytes.WellFormed.Def] → [Bytes.usage.Def] → [Bytes.label.Def] → (keyUsage: Usage) → (key msg: Bytes) → ProofTrace → Prop

/-- Port of `mac_crypto_predicate.pred_later`. -/
public
class MacPred.Lawful [Bytes.Invariants.Def] [MacPred] where
  pred_mono:
    [Bytes.WellFormed.mono.Proof] → [Bytes.usage.mono.Proof] → [Bytes.label.mono.Proof] →
    ∀ keyUsg key msg tr1 tr2,
      key.WellFormed tr1 →
      msg.WellFormed tr1 →
      tr1 ≤ tr2 →
      MacPred.Pred keyUsg key msg tr1 →
      MacPred.Pred keyUsg key msg tr2

grind_pattern MacPred.Lawful.pred_mono => tr1 ≤ tr2, MacPred.Pred keyUsg key msg tr1

public
theorem MacPred.Lawful.pred_mono_fast
  [Bytes.Invariants.Def] [MacPred] [MacPred.Lawful] [Bytes.Invariants.Lawful]
  (keyUsg: Usage) (key msg: Bytes) (tr1 tr2: ProofTrace)
  : key.Invariant tr1 →
    msg.Invariant tr1 →
    tr1 ≤ tr2 →
    MacPred.Pred keyUsg key msg tr1 →
    MacPred.Pred keyUsg key msg tr2
:= by grind

grind_pattern [grind_mono] MacPred.Lawful.pred_mono_fast => tr1 ≤ tr2, MacPred.Pred keyUsg key msg tr1

public
def Mac.BytesPart.invariants [MacPred]: Bytes.Invariants.Part Mac.BytesPart.Functor where
  WellFormed := fun {key, msg} rec tr =>
    (rec key) tr ∧
    (rec msg) tr

  usage := fun {key := _, msg := _} _rec _tr =>
    Usage.nothing

  label := fun {key := _, msg} rec tr =>
    (rec msg) tr

  Invariant := fun {key, msg} rec tr =>
    (rec key) tr ∧
    (rec msg) tr ∧
    (
      (
        -- Honest case:
        ∃ keyUsg,
        -- - the key has the usage of mac key
        key.HasUsage keyUsg tr ∧
        keyUsg.type = "MacKey" ∧
        -- - the custom (protocol-specific) invariant hold (authentication)
        MacPred.Pred keyUsg key msg tr
      ) ∨ (
        -- Attacker case:
        -- the attacker knows the key
        (key.label tr).CanFlow Label.pub tr.erase
      )
    )

public
theorem Mac.BytesPart.invariantsLawful [Bytes.Invariants.Def] [MacPred] [MacPred.Lawful]: Bytes.Invariants.Part.Lawful Mac.BytesPart.invariants where

end Definition

combine% part [MacPred] :
  Bytes.Invariants,
  Bytes.Invariants.Lawful [MacPred.Lawful]
from
  Mac

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def] [Bytes has% DySlop.Mac]
variable [MacPred]
variable [Bytes.Invariants.Def] [Bytes.Invariants has% DySlop.Mac]

/-- Port of `bytes_well_formed_mac_compute`. -/
@[simp]
public
theorem macCompute.wellFormed
  (key msg: Bytes) (tr: ProofTrace)
  : (macCompute key msg).WellFormed tr = (key.WellFormed tr ∧ msg.WellFormed tr)
:= by
  simp [macCompute, Bytes.wellFormed_pack, Mac.BytesPart.invariants]

/-- Port of `get_label_mac_compute`. -/
@[simp]
public
theorem macCompute.label
  (key msg: Bytes) (tr: ProofTrace)
  : (macCompute key msg).label tr = msg.label tr
:= by
  simp [macCompute, Bytes.label_pack, Mac.BytesPart.invariants]

/-- Port of `bytes_invariant_mac_compute`. -/
public
theorem macCompute.invariant
  (key: Bytes) (keyUsg: Usage) (msg: Bytes) (tr: ProofTrace)
  : key.Invariant tr →
    msg.Invariant tr →
    key.HasUsage keyUsg tr →
    (
      (
        keyUsg.type = "MacKey" ∧
        MacPred.Pred keyUsg key msg tr
      ) ∨ (
        (key.label tr).CanFlow Label.pub tr.erase
      )
    ) →
    (macCompute key msg).Invariant tr
:= by
  simp [macCompute, Bytes.invariant_pack, Mac.BytesPart.invariants]
  grind

grind_pattern macCompute.invariant => (macCompute key msg).Invariant tr, key.HasUsage keyUsg tr

/-- Port of `bytes_invariant_mac_verify`. -/
public
theorem macVerify.invariant
  (key: Bytes) (keyUsg: Usage) (msg tag: Bytes) (tr: ProofTrace)
  : key.Invariant tr →
    msg.Invariant tr →
    tag.Invariant tr →
    key.HasUsage keyUsg tr →
    macVerify key msg tag →
    (
      (
        keyUsg.type = "MacKey" →
        MacPred.Pred keyUsg key msg tr
      ) ∨ (
        (key.label tr).CanFlow Label.pub tr.erase
      )
    )
:= by
  intro h_key h_msg h_tag h_usg h_verify
  simp only [macVerify] at h_verify
  split at h_verify
  · rename_i key' msg' _
    obtain rfl: tag = ({key := key', msg := msg'}: Mac.BytesPart.Functor Bytes).pack := by grind
    have := Bytes.hasUsage_inj key keyUsg
    simp_all [Bytes.invariant_pack, Mac.BytesPart.invariants]
    grind
  · simp at h_verify

end Invariants

section AttackerKnowledgeTheorem

variable [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
variable [Bytes.Def] [Bytes.Invariants.Def]
variable [Bytes has% DySlop.Mac]
variable [MacPred]
variable [Bytes.Invariants has% DySlop.Mac]

/-- Port of `mac_compute_preserves_publishability`. -/
public
instance: Bytes.publishable_of_attackerKnows.Part macCompute.attackerKnows where
  pf := by
    simp only [macCompute.attackerKnows]
    intro out tr h_tr ⟨key, msg, ⟨ h_out, h_inputs ⟩⟩
    subst h_out
    simp_all [Bytes.Publishable]
    simp [macCompute, Bytes.invariant_pack, Mac.BytesPart.invariants]
    grind

end AttackerKnowledgeTheorem
section AttackerKnowledgeTheorem

combine% part [MacPred] : Bytes.publishable_of_attackerKnows +merge from
  macCompute

end AttackerKnowledgeTheorem

end DySlop.Mac

/-
  Port of the Diffie-Hellman section of `DY.Core.Bytes`.

  Compared to `DY.EquationalTheory.DiffieHellman` in DyLean:
  - `dh` takes its arguments in the order of DY* (`dh sk pk`),
  - the usage of a DH shared secret is given by `DhUsage` (DY*'s `dh_crypto_usage`),
  - the invariant requires one of the secret keys to have the usage `DhKey` (or to be public),
  - when `pk` is not a DH public key, the shared secret is public, and its invariant requires `pk` to be public.
-/

module

public import DY.Bytes
public import DY.Trace
public import DY.Misc.Instances
public import DySlop.EquationalTheories.Common

open DY

namespace DySlop.DiffieHellman

public
class CanDH (Bytes: Type u) where
  /-- Port of `dh_pk`. -/
  dhPk: (sk: Bytes) → Bytes
  /-- Port of `dh`. -/
  dh: (sk: Bytes) → (pk: Bytes) → Bytes

export CanDH (dhPk)
export CanDH (dh)

section Constructors

namespace DhPk

/-- Port of `DhPub`. -/
public
structure BytesPart.Functor (Bytes: Type) where
  sk: Bytes

public
instance: ALaCarte.FunctorSizeOf BytesPart.Functor where
  sizeOf | {sk} => sizeOf sk

public
instance: ALaCarte.Representable BytesPart.Functor where
  CtorId := Unit
  ctors | () => { Data := Unit, nRec := 1 }

  toRepr | {sk} => {
    id := ()
    data := ()
    as := #v[sk]
  }
  fromRepr
  | {id, data, as} =>
    let sk := as[0]
    { sk }
  fromRepr_toRepr | {sk} => by rfl
  toRepr_fromRepr
  | {id, data, as} => by
    simp_all <;> grind
  sizeOf_eq | {sk} => by simp +arith [ALaCarte.FunctorSizeOf.sizeOf]

public instance: ALaCarte.RepresentableDecidableEq BytesPart.Functor where
public instance: ALaCarte.RepresentableOrd BytesPart.Functor where
public instance: Bytes.Part BytesPart.Functor where

public
def BytesPart.length [Bytes.Def]: Bytes.length.Part BytesPart.Functor :=
  fun _ _ =>
    32

-- workaround for lean4#11708
theorem BytesPart.Functor.sizeOf_eq
  [Bytes.Def]
  (x: BytesView BytesPart.Functor)
  : DY.ALaCarte.FunctorSizeOf.sizeOf x = sizeOf x.sk
:= by
  cases x
  simp [DY.ALaCarte.FunctorSizeOf.sizeOf]

grind_pattern BytesPart.Functor.sizeOf_eq => DY.ALaCarte.FunctorSizeOf.sizeOf x

end DhPk

namespace Dh

/-- Port of `Dh`. -/
public
structure BytesPart.Functor (Bytes: Type) where
  sk: Bytes
  pk: Bytes

public
instance: ALaCarte.FunctorSizeOf BytesPart.Functor where
  sizeOf | {sk, pk} => sizeOf sk + sizeOf pk

public
instance: ALaCarte.Representable BytesPart.Functor where
  CtorId := Unit
  ctors | () => { Data := Unit, nRec := 2 }

  toRepr | {sk, pk} => {
    id := ()
    data := ()
    as := #v[sk, pk]
  }
  fromRepr
  | {id, data, as} =>
    let sk := as[0]
    let pk := as[1]
    { sk, pk }
  fromRepr_toRepr | {sk, pk} => by rfl
  toRepr_fromRepr
  | {id, data, as} => by
    simp_all <;> grind
  sizeOf_eq | {sk, pk} => by simp +arith [ALaCarte.FunctorSizeOf.sizeOf]

public instance: ALaCarte.RepresentableDecidableEq BytesPart.Functor where
public instance: ALaCarte.RepresentableOrd BytesPart.Functor where
public instance: Bytes.Part BytesPart.Functor where

public
def BytesPart.length [Bytes.Def]: Bytes.length.Part BytesPart.Functor :=
  fun _ _ =>
    32

end Dh

#combine into Bytes, Bytes.length from
  DhPk,
  Dh

variable [Bytes.Def] [Bytes has% DiffieHellman]

public abbrev DhPk.BytesPart.Functor.pack (x: DhPk.BytesPart.Functor Bytes) := BytesView.pack x
public abbrev Dh.BytesPart.Functor.pack (x: Dh.BytesPart.Functor Bytes) := BytesView.pack x

public
instance: CanDH Bytes where
  dhPk sk :=
    ({sk}: DhPk.BytesPart.Functor Bytes).pack

  dh sk pk :=
    match pk.view? DhPk.BytesPart.Functor with
    | some { sk := sk2 } =>
      if sk ≤ sk2 then
        ({sk := sk, pk := ({sk := sk2}: DhPk.BytesPart.Functor Bytes).pack}: Dh.BytesPart.Functor Bytes).pack
      else
        ({sk := sk2, pk := ({sk := sk}: DhPk.BytesPart.Functor Bytes).pack}: Dh.BytesPart.Functor Bytes).pack
    | none =>
      ({sk, pk}: Dh.BytesPart.Functor Bytes).pack

/-- Port of `dh_shared_secret_lemma`. -/
public
theorem dh_shared_secret_lemma
  (x y: Bytes)
  : dh x (dhPk y) = dh y (dhPk x)
:= by
  simp only [dhPk, dh, BytesView.view?_pack]
  grind

grind_pattern dh_shared_secret_lemma => dh x (dhPk y), dh y (dhPk x)

@[simp]
public
theorem length_dhPk
  [Bytes.length.Def] [Bytes.length has% DiffieHellman]
  (sk: Bytes)
  : Bytes.length (dhPk sk) = 32
:= by
  simp only [dhPk]
  grind [DhPk.BytesPart.length]

end Constructors

section AttackerKnowledge

public
def dhPk.attackerKnows [Bytes.Def] [Bytes has% DiffieHellman]: Bytes.AttackerKnows.Part BytesPart.Functor where
  Pred p out :=
    ∃ sk,
      out = dhPk sk ∧
      p sk

public
def dh.attackerKnows [Bytes.Def] [Bytes has% DiffieHellman]: Bytes.AttackerKnows.Part BytesPart.Functor where
  Pred p out :=
    ∃ sk pk,
      out = dh sk pk ∧
      p sk ∧
      p pk

#combine [Bytes has% DiffieHellman] into Bytes.AttackerKnows.merge from
  dhPk,
  dh

variable [Bytes.Def] [Bytes has% DiffieHellman]
variable [ExecTrace.Def] [Trace.BaseAttackerKnows.Def]
variable [Bytes.AttackerKnows.Def] [Bytes.AttackerKnows has% DiffieHellman]

public
theorem attackerKnows_dhPk
  (sk: Bytes) (tr: ExecTrace)
  : sk.AttackerKnows tr →
    (dhPk sk).AttackerKnows tr
:= by
  intro h_sk
  apply Bytes.AttackerKnows.of_operation dhPk.attackerKnows
  simp only [dhPk.attackerKnows]
  grind

public
theorem attackerKnows_dh
  (sk pk: Bytes) (tr: ExecTrace)
  : sk.AttackerKnows tr →
    pk.AttackerKnows tr →
    (dh sk pk).AttackerKnows tr
:= by
  intro h_sk h_pk
  apply Bytes.AttackerKnows.of_operation dh.attackerKnows
  simp only [dh.attackerKnows]
  grind

end AttackerKnowledge

section Invariants

section Definition

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def]

public
def DhPk.BytesPart.invariants: Bytes.Invariants.Part DhPk.BytesPart.Functor where
  WellFormed := fun {sk := sk} rec tr =>
    (rec sk) tr

  usage := fun {sk := _} _rec _tr =>
    Usage.nothing

  label := fun {sk := _} _rec _tr =>
    Label.pub

  Invariant := fun {sk := sk} rec tr =>
    (rec sk) tr

public
theorem DhPk.BytesPart.invariantsLawful [Bytes.Invariants.Def]: Bytes.Invariants.Part.Lawful DhPk.BytesPart.invariants where

end Definition

section DhPkLemmas

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def] [Bytes has% DiffieHellman]
variable [Bytes.Invariants.Def] [Bytes.Invariants has% DhPk]

/-- Port of `bytes_well_formed_dh_pk`. -/
@[simp]
public
theorem dhPk.wellFormed
  (sk: Bytes) (tr: ProofTrace)
  : (dhPk sk).WellFormed tr = sk.WellFormed tr
:= by
  simp [dhPk, Bytes.wellFormed_pack, DhPk.BytesPart.invariants]

/-- Port of `get_label_dh_pk`. -/
@[simp]
public
theorem dhPk.label
  (sk: Bytes) (tr: ProofTrace)
  : (dhPk sk).label tr = Label.pub
:= by
  simp [dhPk, Bytes.label_pack, DhPk.BytesPart.invariants]

/-- Port of `bytes_invariant_dh_pk`. -/
@[simp]
public
theorem dhPk.invariant
  (sk: Bytes) (tr: ProofTrace)
  : (dhPk sk).Invariant tr = sk.Invariant tr
:= by
  simp [dhPk, Bytes.invariant_pack, DhPk.BytesPart.invariants]

end DhPkLemmas

section Definition

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def]

/--
  Port of `dh_crypto_usage`.
  DY* requires the arguments of `known_peer_usage` and `unknown_peer_usage` to be `DhKey` usages;
  here, these functions are defined on all usages.
-/
public
class DhUsage where
  knownPeerUsage: Usage → Usage → Usage
  unknownPeerUsage: Usage → Usage
  knownPeerUsage_commutes:
    ∀ usg1 usg2,
      usg1.type = "DhKey" →
      usg2.type = "DhKey" →
      knownPeerUsage usg1 usg2 = knownPeerUsage usg2 usg1
  unknownPeerUsage_implies:
    ∀ usg1 usg2,
      usg1.type = "DhKey" →
      usg2.type = "DhKey" →
      unknownPeerUsage usg1 ≠ Usage.nothing →
      knownPeerUsage usg1 usg2 = unknownPeerUsage usg1

/-- Port of `default_dh_crypto_usage`. -/
@[instance_reducible]
public
def DhUsage.default: DhUsage where
  knownPeerUsage _ _ := Usage.nothing
  unknownPeerUsage _ := Usage.nothing
  knownPeerUsage_commutes := by grind
  unknownPeerUsage_implies := by grind

/--
  The usage of `Dh sk1 (DhPub sk2)`,
  given the usages `usg1` of `sk1` and `usg2` of `sk2` (a case of DY*'s `get_usage`).
-/
public
def sharedSecretUsage [DhUsage] (usg1 usg2: Usage): Usage :=
  if usg1.type = "DhKey" then
    if usg2.type = "DhKey" then
      DhUsage.knownPeerUsage usg1 usg2
    else
      DhUsage.unknownPeerUsage usg1
  else if usg2.type = "DhKey" then
    DhUsage.unknownPeerUsage usg2
  else
    Usage.nothing

omit [ExecTrace.Def] [ProofTrace.Def] in
public
theorem sharedSecretUsage_comm [DhUsage] (usg1 usg2: Usage)
  : sharedSecretUsage usg1 usg2 = sharedSecretUsage usg2 usg1
:= by
  have := DhUsage.knownPeerUsage_commutes usg1 usg2
  grind [sharedSecretUsage]

public
def Dh.BytesPart.invariants [Bytes has% DiffieHellman] [DhUsage]: Bytes.Invariants.Part Dh.BytesPart.Functor where
  WellFormed := fun {sk, pk} rec tr =>
      (rec sk) tr ∧
      (rec pk) tr

  usage := fun {sk, pk} rec tr =>
    match _: pk.view? DhPk.BytesPart.Functor with
    | some {sk := sk2} =>
      sharedSecretUsage ((rec sk) tr) ((rec sk2) tr)
    | none =>
      if ((rec sk) tr).type = "DhKey" then
        DhUsage.unknownPeerUsage ((rec sk) tr)
      else
        Usage.nothing

  label := fun {sk, pk} rec tr =>
    match _: pk.view? DhPk.BytesPart.Functor with
    | some {sk := sk2} =>
      Label.join ((rec sk) tr) ((rec sk2) tr)
    | none => Label.pub

  Invariant := fun {sk, pk} rec tr =>
    match _: pk.view? DhPk.BytesPart.Functor with
    | some {sk := sk2} =>
      (rec sk) tr ∧
      (rec sk2) tr ∧
      (
        (
          -- Honest case:
          -- - one of the keys have the correct usage
          (∃ usg1, sk.HasUsage usg1 tr ∧ usg1.type = "DhKey") ∨
          (∃ usg2, sk2.HasUsage usg2 tr ∧ usg2.type = "DhKey")
        ) ∨ (
          -- Attacker case:
          -- the attacker knows one of the secret keys
          (sk.label tr).CanFlow Label.pub tr.erase ∨
          (sk2.label tr).CanFlow Label.pub tr.erase
        )
      )
    | none =>
      (rec pk) tr ∧
      (rec sk) tr ∧
      (pk.label tr).CanFlow Label.pub tr.erase ∧
      (
        (
          ∃ usg, sk.HasUsage usg tr ∧ usg.type = "DhKey"
        ) ∨ (
          (sk.label tr).CanFlow Label.pub tr.erase
        )
      )

public
theorem Dh.BytesPart.invariantsLawful [Bytes has% DiffieHellman] [DhUsage] [Bytes.Invariants.Def] [Bytes.Invariants has% DhPk]: Bytes.Invariants.Part.Lawful Dh.BytesPart.invariants where
  usage_mono := by
    intro x rec tr1 tr2
    cases x
    simp_all [DhPk.BytesPart.invariants, BytesPart.invariants, DY.ALaCarte.FunctorSizeOf.sizeOf]
    split <;> grind
  label_mono := by
    intro _ x rec tr1 tr2
    cases x
    simp_all [DhPk.BytesPart.invariants, BytesPart.invariants, DY.ALaCarte.FunctorSizeOf.sizeOf]
    split <;> grind
  wellFormed_of_invariant := by
    intro x rec tr
    cases x
    simp_all [DhPk.BytesPart.invariants, BytesPart.invariants, DY.ALaCarte.FunctorSizeOf.sizeOf]
    split <;> grind
  invariant_mono := by
    intro _ _ _ _ x rec tr1 tr2
    cases x
    simp_all [DhPk.BytesPart.invariants, BytesPart.invariants, DY.ALaCarte.FunctorSizeOf.sizeOf]
    split <;> grind

end Definition

#combine [Bytes has% DiffieHellman] [DhUsage] into
  Bytes.Invariants,
  Bytes.Invariants.Lawful [Bytes.Invariants has% DhPk]
from
  DhPk,
  Dh

end Invariants

-- Temporarily close the namespace to define `Bytes.dhLabel` and `Bytes.DhHasUsage`
end DySlop.DiffieHellman

section ExtractDhSk

variable [Bytes.Def] [Bytes has% DySlop.DiffieHellman]

/-- Port of `extract_dh_sk`. -/
public
noncomputable
def DySlop.DiffieHellman.extractDhSk (pk: Bytes): Option Bytes :=
  match pk.view? DySlop.DiffieHellman.DhPk.BytesPart.Functor with
  | some { sk } =>
    some sk
  | none => none

theorem DySlop.DiffieHellman.dhPk_extractDhSk (b: Bytes):
  match extractDhSk b with
  | none => True
  | some sk => b = DySlop.DiffieHellman.dhPk sk
:= by
  simp [extractDhSk, DySlop.DiffieHellman.dhPk]
  grind

variable [ExecTrace.Def] [ProofTrace.Def]

/-- Port of `extract_dh_sk_preserves_well_formedness`. -/
theorem DySlop.DiffieHellman.extractDhSk.preserves_WellFormed
  [DySlop.DiffieHellman.DhUsage]
  [Bytes.Invariants.Def] [Bytes.Invariants has% DySlop.DiffieHellman]
: ExtractPreservesWellFormed extractDhSk
:= by
  simp [ExtractPreservesWellFormed]
  grind [DySlop.DiffieHellman.dhPk_extractDhSk, DySlop.DiffieHellman.dhPk.wellFormed]

/-- Port of `get_dh_label`. -/
public
noncomputable
def DY.Bytes.dhLabel
  [Bytes.Invariants.Def]
  (pk: Bytes) (tr: ProofTrace): Label
:=
  Bytes.xxxLabel DySlop.DiffieHellman.extractDhSk pk tr

/-- Port of `get_dh_label_dh_pk`. -/
public
theorem DY.Bytes.dhLabel_dhPk
  [Bytes.Invariants.Def]
  (sk: Bytes) (tr: ProofTrace)
  : (DySlop.DiffieHellman.dhPk sk).dhLabel tr = sk.label tr
:= by
  simp [Bytes.dhLabel, Bytes.xxxLabel, DySlop.DiffieHellman.extractDhSk, DySlop.DiffieHellman.dhPk]
  grind

grind_pattern DY.Bytes.dhLabel_dhPk => (DySlop.DiffieHellman.dhPk sk).dhLabel tr

public
theorem DY.Bytes.dhLabel.mono
  [DySlop.DiffieHellman.DhUsage]
  [Bytes.Invariants.Def] [Bytes.Invariants has% DySlop.DiffieHellman]
  [Bytes.label.mono.Proof]
  (b: Bytes) (tr1 tr2: ProofTrace)
  : b.WellFormed tr1 →
    tr1 ≤ tr2 →
    b.dhLabel tr1 = b.dhLabel tr2
:= by
  simp only [Bytes.dhLabel]
  apply Bytes.xxxLabel.mono DySlop.DiffieHellman.extractDhSk DySlop.DiffieHellman.extractDhSk.preserves_WellFormed

grind_pattern DY.Bytes.dhLabel.mono => tr1 ≤ tr2, b.dhLabel tr1

public
theorem DY.Bytes.dhLabel.mono_fast
  [DySlop.DiffieHellman.DhUsage]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [Bytes.Invariants has% DySlop.DiffieHellman]
  (b: Bytes) (tr1 tr2: ProofTrace)
  : b.Invariant tr1 →
    tr1 ≤ tr2 →
    b.dhLabel tr1 = b.dhLabel tr2
:= by grind

grind_pattern [grind_mono] DY.Bytes.dhLabel.mono_fast => tr1 ≤ tr2, b.dhLabel tr1

/-- Port of `has_dh_usage`. -/
public
def DY.Bytes.DhHasUsage
  [Bytes.Invariants.Def]
  (pk: Bytes) (usg: Usage) (tr: ProofTrace): Prop
:=
  Bytes.XXXHasUsage DySlop.DiffieHellman.extractDhSk pk usg tr

/-- Port of `has_dh_usage_dh_pk`. -/
public
theorem DY.Bytes.dhHasUsage_dhPk
  [Bytes.Invariants.Def]
  (sk: Bytes) (usg: Usage) (tr: ProofTrace)
  : (DySlop.DiffieHellman.dhPk sk).DhHasUsage usg tr = sk.HasUsage usg tr
:= by
  simp [Bytes.DhHasUsage, Bytes.XXXHasUsage, DySlop.DiffieHellman.extractDhSk, DySlop.DiffieHellman.dhPk]
  grind

grind_pattern DY.Bytes.dhHasUsage_dhPk => (DySlop.DiffieHellman.dhPk sk).DhHasUsage usg tr

public
theorem DY.Bytes.DhHasUsage.mono
  [DySlop.DiffieHellman.DhUsage]
  [Bytes.Invariants.Def] [Bytes.Invariants has% DySlop.DiffieHellman]
  [Bytes.usage.mono.Proof] [Bytes.label.mono.Proof]
  (b: Bytes) (usg: Usage) (tr1 tr2: ProofTrace)
  : b.WellFormed tr1 →
    tr1 ≤ tr2 →
    b.DhHasUsage usg tr1 →
    b.DhHasUsage usg tr2
:= by
  simp only [Bytes.DhHasUsage]
  apply Bytes.XXXHasUsage.mono DySlop.DiffieHellman.extractDhSk DySlop.DiffieHellman.extractDhSk.preserves_WellFormed

grind_pattern DY.Bytes.DhHasUsage.mono => tr1 ≤ tr2, b.DhHasUsage usg tr1

public
theorem DY.Bytes.DhHasUsage.mono_fast
  [DySlop.DiffieHellman.DhUsage]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [Bytes.Invariants has% DySlop.DiffieHellman]
  (b: Bytes) (usg: Usage) (tr1 tr2: ProofTrace)
  : b.Invariant tr1 →
    tr1 ≤ tr2 →
    b.DhHasUsage usg tr1 →
    b.DhHasUsage usg tr2
:= by grind

grind_pattern [grind_mono] DY.Bytes.DhHasUsage.mono_fast => tr1 ≤ tr2, b.DhHasUsage usg tr1

end ExtractDhSk

namespace DySlop.DiffieHellman

section Invariants

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def] [Bytes has% DiffieHellman]
variable [DhUsage]
variable [Bytes.Invariants.Def] [Bytes.Invariants has% DiffieHellman]

/-- Port of `bytes_well_formed_dh`. -/
@[simp]
public
theorem dh.wellFormed
  (sk pk: Bytes) (tr: ProofTrace)
  : (dh sk pk).WellFormed tr = (sk.WellFormed tr ∧ pk.WellFormed tr)
:= by
  simp only [dh]
  split
  · rename_i sk2 _
    obtain rfl: pk = ({sk := sk2}: DhPk.BytesPart.Functor Bytes).pack := by grind
    split <;> simp [Dh.BytesPart.invariants, DhPk.BytesPart.invariants] <;> grind
  · simp [Dh.BytesPart.invariants]

/-- Port of `get_label_dh`. -/
@[simp]
public
theorem dh.label
  (sk pk: Bytes) (tr: ProofTrace)
  : (dh sk pk).label tr = Label.join (sk.label tr) (pk.dhLabel tr)
:= by
  simp only [dh, Bytes.dhLabel, Bytes.xxxLabel, extractDhSk]
  split
  · rename_i sk2 _
    obtain rfl: pk = ({sk := sk2}: DhPk.BytesPart.Functor Bytes).pack := by grind
    split <;> simp [Dh.BytesPart.invariants] <;> grind [Label.join_comm]
  · simp only [Bytes.label_pack, Dh.BytesPart.invariants]
    split <;> grind

/-- Port of `bytes_invariant_dh`. -/
public
theorem dh.invariant
  (sk: Bytes) (skUsg: Usage) (pk: Bytes) (tr: ProofTrace)
  : sk.Invariant tr →
    sk.HasUsage skUsg tr →
    skUsg.type = "DhKey" →
    pk.Publishable tr →
    (dh sk pk).Invariant tr
:= by
  simp only [dh]
  split
  · rename_i sk2 _
    obtain rfl: pk = ({sk := sk2}: DhPk.BytesPart.Functor Bytes).pack := by grind
    split <;> simp [Bytes.Publishable, Dh.BytesPart.invariants, DhPk.BytesPart.invariants] <;> grind
  · simp only [Bytes.invariant_pack, Dh.BytesPart.invariants]
    split <;> grind

grind_pattern dh.invariant => (dh sk pk).Invariant tr, sk.HasUsage skUsg tr

/-- Port of `has_usage_dh_known_peer`. -/
public
theorem dh.hasUsage_knownPeer
  (sk: Bytes) (skUsg: Usage) (pk: Bytes) (pkUsg: Usage) (tr: ProofTrace)
  : sk.HasUsage skUsg tr →
    skUsg.type = "DhKey" →
    pk.DhHasUsage pkUsg tr →
    pkUsg.type = "DhKey" →
    (dh sk pk).HasUsage (DhUsage.knownPeerUsage skUsg pkUsg) tr
:= by
  have := DhUsage.knownPeerUsage_commutes skUsg pkUsg
  simp only [dh, Bytes.HasUsage]
  split
  · rename_i sk2 _
    obtain rfl: pk = ({sk := sk2}: DhPk.BytesPart.Functor Bytes).pack := by grind
    simp only [Bytes.DhHasUsage, Bytes.XXXHasUsage, Bytes.HasUsage, extractDhSk, BytesView.view?_pack] at *
    split <;> simp [Dh.BytesPart.invariants] <;> grind [sharedSecretUsage]
  · simp only [Bytes.label_pack, Dh.BytesPart.invariants]
    split <;> grind

grind_pattern dh.hasUsage_knownPeer =>
  (dh sk pk).HasUsage (DhUsage.knownPeerUsage skUsg pkUsg) tr,
  sk.HasUsage skUsg tr,
  pk.DhHasUsage pkUsg tr

/-- Port of `has_usage_dh_unknown_peer`. -/
public
theorem dh.hasUsage_unknownPeer
  (sk: Bytes) (skUsg: Usage) (pk: Bytes) (tr: ProofTrace)
  : sk.HasUsage skUsg tr →
    skUsg.type = "DhKey" →
    DhUsage.unknownPeerUsage skUsg ≠ Usage.nothing →
    (dh sk pk).HasUsage (DhUsage.unknownPeerUsage skUsg) tr
:= by
  have := DhUsage.unknownPeerUsage_implies skUsg
  have := DhUsage.knownPeerUsage_commutes skUsg
  simp only [dh, Bytes.HasUsage]
  split
  · rename_i sk2 _
    obtain rfl: pk = ({sk := sk2}: DhPk.BytesPart.Functor Bytes).pack := by grind
    split <;> simp [Dh.BytesPart.invariants] <;> grind [sharedSecretUsage]
  · simp only [Bytes.usage_pack, Bytes.label_pack, Dh.BytesPart.invariants]
    split <;> grind

grind_pattern dh.hasUsage_unknownPeer =>
  (dh sk pk).HasUsage (DhUsage.unknownPeerUsage skUsg) tr,
  sk.HasUsage skUsg tr

end Invariants

section AttackerKnowledgeTheorem

variable [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
variable [Bytes.Def] [Bytes.Invariants.Def]
variable [Bytes has% DiffieHellman]
variable [DhUsage]
variable [Bytes.Invariants has% DiffieHellman]

/-- Port of `dh_pk_preserves_publishability`. -/
public
instance: Bytes.publishable_of_attackerKnows.Part dhPk.attackerKnows where
  pf := by
    simp only [dhPk.attackerKnows]
    intro out tr h_tr ⟨sk, ⟨ h_out, h_sk ⟩⟩
    subst h_out
    simp_all [Bytes.Publishable]
    grind

/-- Port of `dh_preserves_publishability`. -/
public
instance: Bytes.publishable_of_attackerKnows.Part dh.attackerKnows where
  pf := by
    simp only [dh.attackerKnows]
    intro out tr h_tr ⟨sk, pk, ⟨ h_out, h_sk, h_pk ⟩⟩
    subst h_out
    simp only [Bytes.Publishable, dh] at *
    split
    · rename_i sk2 _
      obtain rfl: pk = ({sk := sk2}: DhPk.BytesPart.Functor Bytes).pack := by grind
      split <;> simp [Dh.BytesPart.invariants, DhPk.BytesPart.invariants] at * <;> grind
    · simp only [Bytes.invariant_pack, Bytes.label_pack, Dh.BytesPart.invariants]
      split <;> grind

end AttackerKnowledgeTheorem
section AttackerKnowledgeTheorem

#combine [Bytes has% DiffieHellman] [DhUsage] [Bytes.Invariants has% DiffieHellman] into Bytes.publishable_of_attackerKnows.merge from
  dhPk,
  dh

end AttackerKnowledgeTheorem

end DySlop.DiffieHellman

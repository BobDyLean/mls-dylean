/-
  Port of `DY.Lib.Crypto.AEAD.Split`: split AEAD predicates.

  As in DY*, local AEAD predicates have the type of the global one (`AeadPred`, DY*'s `aead_crypto_predicate`),
  and the proof that a local AEAD predicate stays true when the trace grows is a `AeadPred.Mono`
  (the `pred_later` field of DY*'s `aead_crypto_predicate`).
  Local AEAD predicates for the usage tags `tags` are `AeadPred.Local tags`
  (DY*'s `list (string & aead_crypto_predicate)`), e.g.
    `def myPred: AeadPred.Local ["MyTag"] := .single { Pred := ... }`
    `theorem myPredProof [Bytes.Invariants.Def]: AeadPred.LocalProof myPred := .single fun keyUsg ... => ...`
  and are combined with `combine% part AeadPred, AeadPred.Lawful from ...`.
-/

module

public import DySlop.EquationalTheories.Aead
public import DySlop.Lib.Crypto.SplitPredicate
public meta import DySlop.Lib.Utils.SplitFunction

open DY
open DySlop.SplitFunction
open DySlop.SplitPredicate

namespace DySlop.Aead

variable [Bytes.Def] [ExecTrace.Def] [ProofTrace.Def]

/--
  Port of the `pred_later` field of `aead_crypto_predicate`:
  the AEAD predicate `lpred` stays true when the trace grows
  (`AeadPred.Lawful` for a AEAD predicate that is not the global instance).
-/
@[expose, reducible]
public
def AeadPred.Mono [Bytes.Invariants.Def] (lpred: AeadPred): Prop :=
  [Bytes.WellFormed.mono.Proof] → [Bytes.usage.mono.Proof] → [Bytes.label.mono.Proof] →
  ∀ keyUsg key nonce msg ad tr1 tr2,
    key.WellFormed tr1 →
    nonce.WellFormed tr1 →
    msg.WellFormed tr1 →
    ad.WellFormed tr1 →
    tr1 ≤ tr2 →
    AeadPred.Pred (self := lpred) keyUsg key nonce msg ad tr1 →
    AeadPred.Pred (self := lpred) keyUsg key nonce msg ad tr2

/-- Port of `split_aead_predicate_params`. -/
@[expose, reducible]
public
def AeadPred.splitParams: SplitPredicate.Params where
  KeyUsage := Usage
  getTag := SplitPredicate.usageTag "AeadKey"
  Data := Bytes × Bytes × Bytes × Bytes
  LocalPred := AeadPred
  apply lpred := fun [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def] keyUsg data tr =>
    AeadPred.Pred (self := lpred) keyUsg data.1 data.2.1 data.2.2.1 data.2.2.2 tr
  dataWellFormed := fun [Bytes.WellFormed.Def] tr data =>
    data.1.WellFormed tr ∧ data.2.1.WellFormed tr ∧ data.2.2.1.WellFormed tr ∧ data.2.2.2.WellFormed tr
  LocalPredMono := fun [Bytes.Invariants.Def] lpred =>
    lpred.Mono
  apply_mono := fun [Bytes.Invariants.Def] _ h [Bytes.WellFormed.mono.Proof] [Bytes.usage.mono.Proof] [Bytes.label.mono.Proof] keyUsg data tr1 tr2 h_wf h_le h_pred =>
    h keyUsg data.1 data.2.1 data.2.2.1 data.2.2.2 tr1 tr2 h_wf.1 h_wf.2.1 h_wf.2.2.1 h_wf.2.2.2 h_le h_pred

/-- Local AEAD predicates for the usage tags `tags`. -/
public
abbrev AeadPred.Local (tags: List String) := AeadPred.splitParams.Local tags

/-- The AEAD predicate defined by local AEAD predicates. -/
public
def AeadPred.Local.pred {tags: List String} (l: AeadPred.Local tags)
  [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def]
  (keyUsg: Usage) (key nonce msg ad: Bytes) (tr: ProofTrace)
  : Prop
:=
  SplitPredicate.Params.Local.pred l keyUsg (key, nonce, msg, ad) tr

public
theorem AeadPred.Local.pred_single
  {tag: String} (lpred: AeadPred)
  [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def]
  (keyUsg: Usage) (key nonce msg ad: Bytes) (tr: ProofTrace)
  : keyUsg.type = "AeadKey" →
    keyUsg.tag = tag →
    AeadPred.Local.pred (Locals.single (tag := tag) lpred) keyUsg key nonce msg ad tr = AeadPred.Pred (self := lpred) keyUsg key nonce msg ad tr
:=
  fun h_type h_tag =>
    SplitPredicate.Params.Local.pred_single AeadPred.splitParams (tag := tag) lpred keyUsg (key, nonce, msg, ad) tr (SplitPredicate.usageTag_eq_some h_type h_tag)

/-- Port of `has_aead_predicate`. -/
@[has_suffix aeadPred]
public
class AeadPred.Has [AeadPred] {tags: List String} (l: AeadPred.Local tags): Prop where
  pred_eq:
    ∀ [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def] (keyUsg: Usage) (key nonce msg ad: Bytes) (tr: ProofTrace),
      keyUsg.type = "AeadKey" →
      keyUsg.tag ∈ tags →
      AeadPred.Pred keyUsg key nonce msg ad tr = l.pred keyUsg key nonce msg ad tr

public
instance AeadPred.Has.ofHasStep
  [AeadPred] {tags1 tags2: List String} (l1: AeadPred.Local tags1) (l2: AeadPred.Local tags2)
  [HasStep l1 l2] [h: AeadPred.Has l2]
  : AeadPred.Has l1
where
  pred_eq keyUsg key nonce msg ad tr h_type h_tag := by
    rw [h.pred_eq keyUsg key nonce msg ad tr h_type (HasStep.mem_tags l1 l2 _ h_tag)]
    exact SplitPredicate.Params.Local.pred_of_hasStep _ l1 l2 keyUsg (key, nonce, msg, ad) tr _ (SplitPredicate.usageTag_eq_some h_type rfl) h_tag

/-- Port of `mk_aead_predicate`. -/
@[instance_reducible]
public
def AeadPred.ofLocal {tags: List String} (l: AeadPred.Local tags): AeadPred where
  Pred := l.pred

/-- Port of `mk_aead_predicate_correct`. -/
public
theorem AeadPred.ofLocal_has {tags: List String} (l: AeadPred.Local tags):
  letI := AeadPred.ofLocal l
  AeadPred.Has l
:= by
  letI := AeadPred.ofLocal l
  exact ⟨fun _ _ _ _ _ _ _ _ => rfl⟩

/-- Local AEAD predicates stay true when the trace grows. -/
public
abbrev AeadPred.LocalProof [Bytes.Invariants.Def] {tags: List String} (l: AeadPred.Local tags): Prop :=
  SplitPredicate.Params.Local.Mono l

public
theorem AeadPred.LocalProof.single
  [Bytes.Invariants.Def] {tag: String} {lpred: AeadPred}
  : lpred.Mono →
    AeadPred.LocalProof (Locals.single (tag := tag) lpred)
:=
  Locals.All.single (prop := fun _ lpred => AeadPred.splitParams.LocalPredMono lpred)

public
theorem AeadPred.LocalProof.combine
  [Bytes.Invariants.Def] {n: Nat} (ls: Fin n → (tags: List String) × AeadPred.Local tags)
  : (∀ id, AeadPred.LocalProof (ls id).2) →
    AeadPred.LocalProof (Locals.combine ls)
:=
  Locals.All.combine

/-- Port of the `pred_later` field of `mk_aead_predicate`. -/
public
theorem AeadPred.LocalProof.toGlobal
  [Bytes.Invariants.Def] {tags: List String} {l: AeadPred.Local tags}
  : AeadPred.LocalProof l →
    letI := AeadPred.ofLocal l
    AeadPred.Lawful
:= by
  intro h
  letI := AeadPred.ofLocal l
  exact ⟨fun keyUsg key nonce msg ad tr1 tr2 h_key h_nonce h_msg h_ad h_le =>
    SplitPredicate.Params.Local.Mono.pred_mono _ l h keyUsg (key, nonce, msg, ad) tr1 tr2 ⟨h_key, h_nonce, h_msg, h_ad⟩ h_le⟩

combine% component AeadPred := AeadPred

combine% component AeadPred.Lawful := AeadPred.Lawful

end DySlop.Aead

namespace DY.Meta.CombineMacro

macro_rules
  | `(command| combine_one% $kind AeadPred $_:combine_option* $params:bracketedBinder* from $sources,*) => do
    let toplevel := isToplevel kind
    let baseParams := #[← `(bracketedBinder| [DY.Bytes.Def]), ← `(bracketedBinder| [DY.ExecTrace.Def]), ← `(bracketedBinder| [DY.ProofTrace.Def])]
    let params := if toplevel then params else baseParams ++ params
    return Lean.mkNullNode <| ← DySlop.SplitFunction.Combine.mkCombine toplevel params sources.getElems {
      name := `aeadPred
      localTypeName := ``DySlop.Aead.AeadPred.Local
      mkTopLevel := DySlop.SplitFunction.Combine.globalInstances
        ``DySlop.Aead.AeadPred ``DySlop.Aead.AeadPred.ofLocal ``DySlop.Aead.AeadPred.Has ``DySlop.Aead.AeadPred.ofLocal_has
    }

macro_rules
  | `(command| combine_one% $kind AeadPred.Lawful $_:combine_option* $params:bracketedBinder* from $sources,*) => do
    let toplevel := isToplevel kind
    let baseParams := #[← `(bracketedBinder| [DY.Bytes.Def]), ← `(bracketedBinder| [DY.ExecTrace.Def]), ← `(bracketedBinder| [DY.ProofTrace.Def]), ← `(bracketedBinder| [DY.Bytes.Invariants.Def])]
    let params := if toplevel then params else baseParams ++ params
    return Lean.mkNullNode <| ← DySlop.SplitFunction.Combine.mkProofCombine toplevel params sources.getElems {
      name := `aeadPredProof
      refereeName := `aeadPred
      localProofName := ``DySlop.Aead.AeadPred.LocalProof
      combineName := ``DySlop.Aead.AeadPred.LocalProof.combine
      mkTopLevel := DySlop.SplitFunction.Combine.globalProofInstance
        ``DySlop.Aead.AeadPred.Lawful ``DySlop.Aead.AeadPred.LocalProof.toGlobal
    }

end DY.Meta.CombineMacro

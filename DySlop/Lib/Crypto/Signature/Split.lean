/-
  Port of `DY.Lib.Crypto.Signature.Split`: split sign predicates.

  As in DY*, local sign predicates have the type of the global one (`SignPred`, DY*'s `sign_crypto_predicate`),
  and the proof that a local sign predicate stays true when the trace grows is a `SignPred.Mono`
  (the `pred_later` field of DY*'s `sign_crypto_predicate`).
  Local sign predicates for the usage tags `tags` are `SignPred.Local tags`
  (DY*'s `list (string & sign_crypto_predicate)`), e.g.
    `def myPred: SignPred.Local ["MyTag"] := .single { Pred := ... }`
    `theorem myPredProof [Bytes.Invariants.Def]: SignPred.LocalProof myPred := .single fun skUsg ... => ...`
  and are combined with `combine% part SignPred, SignPred.Lawful from ...`.
-/

module

public import DySlop.EquationalTheories.Signature
public import DySlop.Lib.Crypto.SplitPredicate
public meta import DySlop.Lib.Utils.SplitFunction

open DY
open DySlop.SplitFunction
open DySlop.SplitPredicate

namespace DySlop.Signature

variable [Bytes.Def] [ExecTrace.Def] [ProofTrace.Def]

/--
  Port of the `pred_later` field of `sign_crypto_predicate`:
  the sign predicate `lpred` stays true when the trace grows
  (`SignPred.Lawful` for a sign predicate that is not the global instance).
-/
@[expose, reducible]
public
def SignPred.Mono [Bytes.Invariants.Def] (lpred: SignPred): Prop :=
  [Bytes.WellFormed.mono.Proof] → [Bytes.usage.mono.Proof] → [Bytes.label.mono.Proof] →
  ∀ skUsg vk msg tr1 tr2,
    vk.WellFormed tr1 →
    msg.WellFormed tr1 →
    tr1 ≤ tr2 →
    SignPred.Pred (self := lpred) skUsg vk msg tr1 →
    SignPred.Pred (self := lpred) skUsg vk msg tr2

/-- Port of `split_sign_predicate_params`. -/
@[expose, reducible]
public
def SignPred.splitParams: SplitPredicate.Params where
  KeyUsage := Usage
  getTag := SplitPredicate.usageTag "SigKey"
  Data := Bytes × Bytes
  LocalPred := SignPred
  apply lpred := fun [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def] skUsg data tr =>
    SignPred.Pred (self := lpred) skUsg data.1 data.2 tr
  dataWellFormed := fun [Bytes.WellFormed.Def] tr data =>
    data.1.WellFormed tr ∧ data.2.WellFormed tr
  LocalPredMono := fun [Bytes.Invariants.Def] lpred =>
    lpred.Mono
  apply_mono := fun [Bytes.Invariants.Def] _ h [Bytes.WellFormed.mono.Proof] [Bytes.usage.mono.Proof] [Bytes.label.mono.Proof] skUsg data tr1 tr2 h_wf h_le h_pred =>
    h skUsg data.1 data.2 tr1 tr2 h_wf.1 h_wf.2 h_le h_pred

/-- Local sign predicates for the usage tags `tags`. -/
public
abbrev SignPred.Local (tags: List String) := SignPred.splitParams.Local tags

/-- The sign predicate defined by local sign predicates. -/
public
def SignPred.Local.pred {tags: List String} (l: SignPred.Local tags)
  [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def]
  (skUsg: Usage) (vk msg: Bytes) (tr: ProofTrace)
  : Prop
:=
  SplitPredicate.Params.Local.pred l skUsg (vk, msg) tr

public
theorem SignPred.Local.pred_single
  {tag: String} (lpred: SignPred)
  [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def]
  (skUsg: Usage) (vk msg: Bytes) (tr: ProofTrace)
  : skUsg.type = "SigKey" →
    skUsg.tag = tag →
    SignPred.Local.pred (Locals.single (tag := tag) lpred) skUsg vk msg tr = SignPred.Pred (self := lpred) skUsg vk msg tr
:=
  fun h_type h_tag =>
    SplitPredicate.Params.Local.pred_single SignPred.splitParams (tag := tag) lpred skUsg (vk, msg) tr (SplitPredicate.usageTag_eq_some h_type h_tag)

/-- Port of `has_sign_predicate`. -/
@[has_suffix signPred]
public
class SignPred.Has [SignPred] {tags: List String} (l: SignPred.Local tags): Prop where
  pred_eq:
    ∀ [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def] (skUsg: Usage) (vk msg: Bytes) (tr: ProofTrace),
      skUsg.type = "SigKey" →
      skUsg.tag ∈ tags →
      SignPred.Pred skUsg vk msg tr = l.pred skUsg vk msg tr

public
instance SignPred.Has.ofHasStep
  [SignPred] {tags1 tags2: List String} (l1: SignPred.Local tags1) (l2: SignPred.Local tags2)
  [HasStep l1 l2] [h: SignPred.Has l2]
  : SignPred.Has l1
where
  pred_eq skUsg vk msg tr h_type h_tag := by
    rw [h.pred_eq skUsg vk msg tr h_type (HasStep.mem_tags l1 l2 _ h_tag)]
    exact SplitPredicate.Params.Local.pred_of_hasStep _ l1 l2 skUsg (vk, msg) tr _ (SplitPredicate.usageTag_eq_some h_type rfl) h_tag

/-- Port of `mk_sign_predicate`. -/
@[instance_reducible]
public
def SignPred.ofLocal {tags: List String} (l: SignPred.Local tags): SignPred where
  Pred := l.pred

/-- Port of `mk_sign_predicate_correct`. -/
public
theorem SignPred.ofLocal_has {tags: List String} (l: SignPred.Local tags):
  letI := SignPred.ofLocal l
  SignPred.Has l
:= by
  letI := SignPred.ofLocal l
  exact ⟨fun _ _ _ _ _ _ => rfl⟩

/-- Local sign predicates stay true when the trace grows. -/
public
abbrev SignPred.LocalProof [Bytes.Invariants.Def] {tags: List String} (l: SignPred.Local tags): Prop :=
  SplitPredicate.Params.Local.Mono l

public
theorem SignPred.LocalProof.single
  [Bytes.Invariants.Def] {tag: String} {lpred: SignPred}
  : lpred.Mono →
    SignPred.LocalProof (Locals.single (tag := tag) lpred)
:=
  Locals.All.single (prop := fun _ lpred => SignPred.splitParams.LocalPredMono lpred)

public
theorem SignPred.LocalProof.combine
  [Bytes.Invariants.Def] {n: Nat} (ls: Fin n → (tags: List String) × SignPred.Local tags)
  : (∀ id, SignPred.LocalProof (ls id).2) →
    SignPred.LocalProof (Locals.combine ls)
:=
  Locals.All.combine

/-- Port of the `pred_later` field of `mk_sign_predicate`. -/
public
theorem SignPred.LocalProof.toGlobal
  [Bytes.Invariants.Def] {tags: List String} {l: SignPred.Local tags}
  : SignPred.LocalProof l →
    letI := SignPred.ofLocal l
    SignPred.Lawful
:= by
  intro h
  letI := SignPred.ofLocal l
  exact ⟨fun skUsg vk msg tr1 tr2 h_vk h_msg h_le =>
    SplitPredicate.Params.Local.Mono.pred_mono _ l h skUsg (vk, msg) tr1 tr2 ⟨h_vk, h_msg⟩ h_le⟩

combine% component SignPred := SignPred

combine% component SignPred.Lawful := SignPred.Lawful

end DySlop.Signature

namespace DY.Meta.CombineMacro

macro_rules
  | `(command| combine_one% $kind SignPred $_:combine_option* $params:bracketedBinder* from $sources,*) => do
    let toplevel := isToplevel kind
    let baseParams := #[← `(bracketedBinder| [DY.Bytes.Def]), ← `(bracketedBinder| [DY.ExecTrace.Def]), ← `(bracketedBinder| [DY.ProofTrace.Def])]
    let params := if toplevel then params else baseParams ++ params
    return Lean.mkNullNode <| ← DySlop.SplitFunction.Combine.mkCombine toplevel params sources.getElems {
      name := `signPred
      localTypeName := ``DySlop.Signature.SignPred.Local
      mkTopLevel := DySlop.SplitFunction.Combine.globalInstances
        ``DySlop.Signature.SignPred ``DySlop.Signature.SignPred.ofLocal ``DySlop.Signature.SignPred.Has ``DySlop.Signature.SignPred.ofLocal_has
    }

macro_rules
  | `(command| combine_one% $kind SignPred.Lawful $_:combine_option* $params:bracketedBinder* from $sources,*) => do
    let toplevel := isToplevel kind
    let baseParams := #[← `(bracketedBinder| [DY.Bytes.Def]), ← `(bracketedBinder| [DY.ExecTrace.Def]), ← `(bracketedBinder| [DY.ProofTrace.Def]), ← `(bracketedBinder| [DY.Bytes.Invariants.Def])]
    let params := if toplevel then params else baseParams ++ params
    return Lean.mkNullNode <| ← DySlop.SplitFunction.Combine.mkProofCombine toplevel params sources.getElems {
      name := `signPredProof
      refereeName := `signPred
      localProofName := ``DySlop.Signature.SignPred.LocalProof
      combineName := ``DySlop.Signature.SignPred.LocalProof.combine
      mkTopLevel := DySlop.SplitFunction.Combine.globalProofInstance
        ``DySlop.Signature.SignPred.Lawful ``DySlop.Signature.SignPred.LocalProof.toGlobal
    }

end DY.Meta.CombineMacro

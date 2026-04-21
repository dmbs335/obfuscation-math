# Obfuscation-Aware Semantic Diff

This document explains how to compare two protected binaries without being
misled by packing noise, dispatcher rewrites, or virtualization scaffolding.

## Principle

The right diff target is not the protected code itself.

The right diff target is the recovered canonical semantic object:

- recovered observable quotient
- canonical residual machine
- distinguishing traces

## Three Levels Of Change

### 1. No effective change

Protected code changed, but the canonical semantic target did not.

Typical causes:

- different packing stub layout
- different junk blocks
- different dispatcher arrangement
- different handler order

Relevant results:

- `no_effective_recovered_change_of_canonical_isomorphism`
- `traceQuotientUniversalWitnesses_are_isomorphic`

Interpretation:

- the sample changed syntactically
- it did not change semantically

### 2. Structural but not externally visible change

Recovered host quotient changed, but the final semantic trace language did not.

Typical causes:

- protector update
- stronger dispatcher encoding
- different internal VM arrangement

Interpretation:

- implementation changed
- payload semantics stayed the same

### 3. Effective semantic change

Canonical residual machines differ and the difference is witnessed by a finite
distinguishing trace.

Relevant results:

- `effective_recovered_change_iff_exists_distinguishing_trace`
- `effective_recovered_change_iff_exists_regex_separator`
- `minimal_recovered_distinguishing_trace_yields_minimal_derivative_depth`

Interpretation:

- this is the first level that should count as a real program delta

## Recommended Diff Workflow

### Step 1. Recover both samples through the same pipeline

Use the same:

- dump certification rule
- observation policy
- refinement strategy
- semantic projection
- minimization procedure

Otherwise the diff may compare two different semantic targets.

### Step 2. Minimize both sides

Normalize both samples to canonical residual machines before comparing.

This removes:

- representative choice noise
- quotient naming noise
- implementation layout noise

### Step 3. Check canonical isomorphism

If the canonical machines are isomorphic, report:

- no effective semantic change

If not, continue.

### Step 4. Extract a witness

Look for:

- a distinguishing trace
- or a separating residual regex witness

These explain the change in a form that survives obfuscation.

### Step 5. Localize the change

Project the distinguishing trace back through the recovery pipeline:

- canonical semantic machine
- semantic graph
- practical quotient
- host protected trace

This gives a much better localization target than raw binary diff.

## Practical Output Format

A good semantic diff report should include:

- whether the canonical semantic targets are isomorphic
- whether there is any effective semantic change
- shortest distinguishing trace if one exists
- corresponding semantic states or quotient classes
- optional host-side trace projection for analyst replay

## Why This Is Better Than Raw Diff

Raw diff answers:

- what bytes changed

Obfuscation-aware semantic diff answers:

- what behavior changed
- what did not change despite obfuscation noise
- how to witness the real difference with a finite trace

That is much closer to what reverse engineers, malware analysts, and protector
researchers actually care about.

# ObfuscationMath

`ObfuscationMath` is a standalone Lean 4 project for a finite-state mathematics
of obfuscation and deobfuscation.

The first milestone formalizes one flagship claim:

> CFG recoverability comes from a finite, control-faithful abstraction, not from
> a merely finite set of deterministic blocks.

It now also includes the quotient-level generalization:

> a finite control congruence yields recoverability of the quotient CFG.

The project intentionally stays Lean-core-friendly. It uses finite carriers,
lists, explicit representative sets, and a bounded worklist closure instead of
heavy graph libraries.

## Layout

- `ObfuscationMath/Core`: finite machines, control states, graphs, and abstractions
- `ObfuscationMath/Theorems`: abstraction-level and congruence-level recoverability theorems
- `ObfuscationMath/Examples`: small worked machines
- `docs`: design notes and theorem catalog

## Build

Use the local PowerShell wrapper so `lake` runs with a writable `ELAN_HOME`:

```powershell
./build.ps1
```

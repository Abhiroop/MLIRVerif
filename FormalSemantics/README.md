# Formal Semantics

A semantics for CUDA Tile IR in Lean 4, translated from the
[Tile IR specification](https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html),
for verifying the passes of the cuTile compiler. 🚧

Build with `lake build`. Currently, no Mathlib dependency (might change).

The [memory model](../MemoryModel) is developed separately from this project and will become a dependency.


## Project Structure

```
├── Comparisons.lean
├── Integers.lean
├── Passes
│   ├── Opt.lean
│   ├── Pass.lean
│   ├── Rewrite.lean
│   └── SelectToNot.lean
├── TileIR
│   ├── Examples.lean
│   ├── SSASyntax.lean
│   └── Semantics.lean
├── TileOps.lean
├── TileRep
│   ├── OldTileReps.lean
│   └── ShapedTile.lean -- the core tile type inspired from Accelerate
└── Validation.lean

```

## Target Theorem

Inspired from CompCertTSO (although extremely different setup)

```lean
def validated (p : Program) : Option Program :=
  let q := compilerPass p
  if refines q (opt p) then some q else none

theorem validated_correct : ∀ (p q : Program) (args : Args),
    validated p = some q →
      behaviours TileIRMemoryModel q args ⊆ behaviours TileIRMemoryModel p args

-- Several auxillary lemmas are required to rule out vacuous cases
```

For every program `p` and all arguments `args`: if `validated p` is defined, every behaviour
of its result is a behaviour of `p`. A program that can have undefined behaviour on `args`
has every behaviour. `behaviours M p args` is the set of outcomes `p` can have on `args` under the memory model `M`.

`compilerPass` is a real-world compiler pass. `opt` is the same pass, defined and proved correct in Lean. `refines` is syntactic equality modulo constraints (which might require serious work).


## Features and Status
| Tile IR                                                                                         | Lean                                                                    |
| ----------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------- |
| `tile<i32>`, `constant`, `addi`, in two's complement                                            | [`Integers.lean`](FormalSemantics/Integers.lean)                        |
| `cmpi`, `mini`, `maxi`, `select`, `xori` on `i1`                                                | [`Comparisons.lean`](FormalSemantics/Comparisons.lean)                  |
| Tiles of any shape                                                                              | [`TileRep/ShapedTile.lean`](FormalSemantics/TileRep/ShapedTile.lean)    |
| `permute`, `reduce`                                                                             | [`TileOps.lean`](FormalSemantics/TileOps.lean)                          |
| SSA statements                                                                                  | [`TileIR/SSASyntax.lean`](FormalSemantics/TileIR/SSASyntax.lean)        |
| Evaluator for straight-line integer code                                                        | [`TileIR/Semantics.lean`](FormalSemantics/TileIR/Semantics.lean) 🚧     |
| cuTile's loop splitter: the bounds it computes                                                  | [`TileIR/Examples.lean`](FormalSemantics/TileIR/Examples.lean)          |
| Compiler passes, and composing them                                                             | [`Passes/Pass.lean`](FormalSemantics/Passes/Pass.lean)                  |
| Correctness of a pass by its outcome and memory, instead of its environment                     | [`Passes/Pass.lean`](FormalSemantics/Passes/Pass.lean) 🚧               |
| Rewriting a program with a rule                                                                 | [`Passes/Rewrite.lean`](FormalSemantics/Passes/Rewrite.lean) 🚧         |
| `select` → `xori`, a rewrite rule from cuda-tile                                                | [`Passes/SelectToNot.lean`](FormalSemantics/Passes/SelectToNot.lean) 🚧 |
| `opt`: every pass, in order                                                                     | [`Passes/Opt.lean`](FormalSemantics/Passes/Opt.lean)                    |
| `absi`, `subi`, `negi`, `muli`, `mulhii`, `divi`, `remi`, `shli`, `shri`, `mmai`, `andi`, `ori` | 🚧                                                                      |
| Evaluating `if` and `for`; floats; views, tokens, loads and stores                              | 🚧                                                                      |
| Translation validation on cuTile passes                                                         | [`Validation.lean`](FormalSemantics/Validation.lean) 🚧                 |


## Spec and Compiler Sources

- [CUDA Tile IR specification](https://docs.nvidia.com/cuda/tile-ir/13.5/)
- [cuTile Python](https://github.com/NVIDIA/cutile-python), the Python frontend for TileIR
- [cuda-tile](https://github.com/NVIDIA/cuda-tile), the Tile IR dialect and tools

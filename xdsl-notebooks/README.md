# xDSL notebooks

Notebooks from xDSL's tutorials (`docs/notebooks` in the
[xDSL repository](https://github.com/xdslproject/xdsl)), worked through.

- `builder.py`: building IR with operation constructors and the `Builder` (upstream `builders.py`).
- `traversing.py`: parsing IR and walking it (upstream `traversing_ir.py`).
- `ir_gen.py`: an IR emitter for SymPy expressions (upstream `ir_gen.py`).

Each notebook lists its dependencies in its header. To open one:

    uvx marimo edit --sandbox builder.py

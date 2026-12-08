# /// script
# requires-python = ">=3.11"
# dependencies = ["cuda-tile[tileiras]"]
# ///
"""A kernel using the tile operations of World 3: elementwise addi, constant, permute, reduce.
Prints the Tile IR cuTile emits. No GPU needed.

Run it with:  uv run tile_ops.py
"""
import io, os
os.environ["CUDA_TILE_LOGS"] = "TILEIR"
import cuda.tile as ct
from cuda.tile.compilation import (ArrayConstraint, CallingConvention, KernelSignature,
                                   export_kernel)

@ct.kernel
def k(a, b, out_t, out_s):
    x = ct.load(a, index=(0, 0), shape=(2, 4))      # tile<2x4xi32>
    y = ct.load(b, index=(0, 0), shape=(2, 4))
    z = x + y                                       # addi
    w = z + ct.zeros((2, 4), dtype=ct.int32)        # constant <i32: 0>, then addi
    v = w + 1                                       # constant <i32: 1>, then addi
    t = ct.transpose(v)                             # permute [1, 0]
    ct.store(out_t, index=(0, 0), tile=t)
    s = ct.sum(v, axis=1)                           # reduce dim=1 with addi
    ct.store(out_s, index=(0,), tile=s)

def array(rank):
    return ArrayConstraint(ct.int32, rank, index_dtype=ct.int32, stride_lower_bound_incl=0,
                           alias_groups=(), may_alias_internally=False,
                           stride_constant=(None,) * (rank - 1) + (1,))

sig = KernelSignature([array(2), array(2), array(2), array(1)],
                      CallingConvention.cutile_python_v1())
export_kernel(k, [sig], io.BytesIO(), output_format="tileir_bytecode")

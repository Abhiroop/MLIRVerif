# /// script
# requires-python = ">=3.11"
# dependencies = ["cuda-tile[tileiras]"]
# ///
"""A first Tile IR kernel. No GPU needed: this compiles the kernel and prints its Tile IR.

Run it with:  uv run first_kernel.py
"""
import io
import os

os.environ["CUDA_TILE_LOGS"] = "TILEIR"  # print the Tile IR

import cuda.tile as ct
from cuda.tile.compilation import (ArrayConstraint, CallingConvention, KernelSignature,
                                   export_kernel)


@ct.kernel
def add(a, b, c):
    i = ct.bid(0)                           # which block am I?
    x = ct.load(a, index=(i,), shape=(4,))  # my 4 numbers from a
    y = ct.load(b, index=(i,), shape=(4,))  # my 4 numbers from b
    ct.store(c, index=(i,), tile=x + y)     # add all 4 at once


# Tell the compiler that a, b and c are 1-D float arrays.
array = ArrayConstraint(ct.float32, 1, index_dtype=ct.int32, stride_lower_bound_incl=0,
                        alias_groups=(), may_alias_internally=False, stride_constant=(1,))
signature = KernelSignature([array] * 3, CallingConvention.cutile_python_v1())
export_kernel(add, [signature], io.BytesIO(), output_format="tileir_bytecode")

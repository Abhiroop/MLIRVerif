# /// script
# requires-python = ">=3.11"
# dependencies = ["cuda-tile[tileiras]"]
# ///
"""One looping kernel, compiled with cuTile's loop splitter on or off. No GPU needed.

Run it with:  uv run loop_split_pair.py on    (or: off)
"""
import io, os, sys
os.environ["CUDA_TILE_LOGS"] = "TILEIR"
import cuda.tile as ct
import cuda.tile._compile as C
from cuda.tile.compilation import (ArrayConstraint, ScalarConstraint, CallingConvention,
                                   KernelSignature, export_kernel)

if sys.argv[1] == "off":
    C.split_loops = lambda block: None   # switch the splitter off

@ct.kernel
def k(a, out, n, c):
    acc = ct.zeros((4,), dtype=ct.float32)
    for i in range(n):
        x = ct.load(a, index=(i,), shape=(4,))
        if i <= c:
            acc = acc + x
        else:
            acc = acc - x
    ct.store(out, index=(ct.bid(0),), tile=acc)

array = ArrayConstraint(ct.float32, 1, index_dtype=ct.int32, stride_lower_bound_incl=0,
                        alias_groups=(), may_alias_internally=False, stride_constant=(1,))
sig = KernelSignature([array, array, ScalarConstraint(ct.int32), ScalarConstraint(ct.int32)],
                      CallingConvention.cutile_python_v1())
export_kernel(k, [sig], io.BytesIO(), output_format="tileir_bytecode")

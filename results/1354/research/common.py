"""Resource limits used by the archived finite check."""
import os

def bound():
    if hasattr(os, "getpriority"):
        priority = os.getpriority(os.PRIO_PROCESS, 0)
        if priority < 17:
            os.nice(17-priority)
    if hasattr(os, "sched_getaffinity"):
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
        os.environ[key] = "1"
    os.environ["PYTHONDONTWRITEBYTECODE"] = "1"

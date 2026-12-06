"""Run a single pinned worker at low priority with RAM, time and resource checks."""
import argparse,json,os,resource,signal,subprocess,sys,time,shutil
from pathlib import Path
SHARED=Path("/workspace/shared/math-open-100-20261130/resources.py")
def measure():
    if SHARED.is_file():
        return json.loads(subprocess.check_output([sys.executable,"-B",str(SHARED)],timeout=12))
    # Portable alternative for replay away from the shared cloud.
    with open("/proc/meminfo") as f:mem={p[0][:-1]:int(p[1]) for p in (l.split() for l in f) if p[0] in ("MemTotal:","MemAvailable:")}
    d=shutil.disk_usage(Path.cwd());cpu=100*os.getloadavg()[0]/len(os.sched_getaffinity(0))
    peak=max(cpu,100*(1-mem["MemAvailable"]/mem["MemTotal"]),100*d.used/d.total)
    return dict(launch_safe=peak<75,pause_new_work=peak>=85,over_90=peak>=90)
def main():
    ap=argparse.ArgumentParser();ap.add_argument("--seconds",type=int,default=1800);ap.add_argument("--mib",type=int,default=1600);ap.add_argument("command",nargs=argparse.REMAINDER);a=ap.parse_args()
    if not a.command:ap.error("Supply a worker command")
    start=time.monotonic()
    m=measure();print("Headroom",m,flush=True)
    while not m["launch_safe"]:
        if time.monotonic()-start>=a.seconds:raise SystemExit("Timed out waiting for safe headroom")
        time.sleep(12);m=measure()
    cores=sorted(os.sched_getaffinity(0))
    def bounded():
        os.nice(max(0,16-os.nice(0)));os.sched_setaffinity(0,{cores[906%len(cores)]})
        resource.setrlimit(resource.RLIMIT_AS,(a.mib*1048576,a.mib*1048576))
        resource.setrlimit(resource.RLIMIT_CPU,(a.seconds,a.seconds+2))
    env=dict(os.environ,OPENBLAS_NUM_THREADS="1",OMP_NUM_THREADS="1",MKL_NUM_THREADS="1",NUMEXPR_NUM_THREADS="1",PYTHONDONTWRITEBYTECODE="1")
    p=subprocess.Popen(a.command,preexec_fn=bounded,env=env,start_new_session=True)
    try:
        while True:
            try:returncode=p.wait(timeout=13);break
            except subprocess.TimeoutExpired:pass
            if time.monotonic()-start>a.seconds:raise TimeoutError("Worker reached its wall-clock limit")
            if measure()["pause_new_work"]:
                os.killpg(p.pid,signal.SIGSTOP);print("Paused for shared resource headroom",flush=True)
                while True:
                    if time.monotonic()-start>a.seconds:raise TimeoutError("Headroom did not recover in time")
                    time.sleep(8)
                    if measure()["launch_safe"]:break
                os.killpg(p.pid,signal.SIGCONT)
        raise SystemExit(returncode)
    finally:
        if p.poll() is None:
            os.killpg(p.pid,signal.SIGCONT);os.killpg(p.pid,signal.SIGTERM)
            try:p.wait(timeout=3)
            except subprocess.TimeoutExpired:os.killpg(p.pid,signal.SIGKILL);p.wait()
if __name__=="__main__":main()

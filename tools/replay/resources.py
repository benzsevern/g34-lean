#!/usr/bin/env python3
"""resources.py LOGDIR SHARD...: time and memory of each shard against the limits of its runner, from resources-N.txt of run_shard.sh.
own memory: not backed by a file, sampled every 10 s. with files: the peak of the control group, which includes the file cache; the cache
fills what is there, so this number may reach the limit without harm. An OOM kill or a time near the limit is the warning."""
import os, sys
print('| Shard | Minutes | Limit | Own memory MB | With files MB | Limit MB | Swap MB | Limit MB | Lowest available MB | OOM kills |\n|' + ' --- |' * 10)
for n in sys.argv[2:]:
    p = os.path.join(sys.argv[1], f'resources-{n}.txt')
    if not os.path.isfile(p): print(f'| {n} | not recorded |' + ' |' * 8); continue
    d = dict(w.split('=', 1) for w in open(p).read().split()[1:])
    def of(a, b): return f'{d[a]} ({100 * int(d[a]) // int(d[b])}%)' if d[a].isdigit() and d[b].isdigit() and int(d[b]) else d[a]
    print('|', ' | '.join([n, of('minutes', 'limit_minutes'), d['limit_minutes'], of('own_memory_peak_mb', 'memory_limit_mb'), of('with_file_cache_peak_mb', 'memory_limit_mb'),
          d['memory_limit_mb'], of('swap_peak_mb', 'swap_limit_mb'), d['swap_limit_mb'], d['lowest_available_mb'], d['oom_kills']]), '|')

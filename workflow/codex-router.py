#!/usr/bin/env python3
"""Project-local model selection and five-worker native concurrency bound.

The native TypeScript driver owns all workflow dispatch, reviews and gates.
This wrapper changes only the model for endpoint-reviewer requests, as the
owner explicitly requested; other command arguments and outputs pass through.
"""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

root = Path(__file__).resolve().parents[1]
prompt = sys.stdin.buffer.read()
# A project-local dispatch pause drains current calls without starting new model work.
# Existing wrapper processes have already passed this check and finish normally.
for line in reversed(prompt.decode('utf-8', errors='replace').splitlines()):
    prefix = '- Read the task context JSON from '
    if not line.startswith(prefix):
        continue
    context_path = Path(line[len(prefix):])
    if context_path.name == 'context.json' and context_path.parent.name.startswith('lean-agent-'):
        context = json.loads(context_path.read_text())
        task_input = context.get('input', context) if isinstance(context, dict) else {}
        directory = task_input.get('directory') if isinstance(task_input, dict) else None
        if directory and Path(directory).resolve().is_relative_to(root):
            pause = Path(directory) / '.lake' / 'lean-workflow-dispatch-pause'
            if pause.exists():
                sys.stderr.write('Operator requested dispatch pause: ' + pause.read_text().strip() + '\n')
                raise SystemExit(75)
    break
review = prompt.startswith(b'- Independently check only the translated endpoint')
args = list(sys.argv[1:])
model = 'gpt-6.1-sol' if review else 'gpt-6.2-sol'
if '--model' not in args:
    raise SystemExit('Native workflow model argument is required')
args[args.index('--model') + 1] = model
# Supervision calls must use the same explicit compaction settings as native workers.
if not any('model_auto_compact_token_limit=' in arg for arg in args):
    args[-1:-1] = ['-c', 'model_context_window=1000000',
                  '-c', 'model_auto_compact_token_limit=500000',
                  '-c', 'model_auto_compact_token_limit_scope="total"']
real = os.environ.get('YOUNG_CODEX_REAL_BIN') or shutil.which('codex')
if not real or Path(real).resolve() == Path(__file__).resolve():
    raise SystemExit('Cannot resolve the actual codex executable')
slots = root / '.lake' / 'agent-slots'
slots.mkdir(parents=True, exist_ok=True)
slot = None
while slot is None:
    for n in range(5):
        candidate = open(slots / str(n), 'a')
        try:
            fcntl.flock(candidate, fcntl.LOCK_EX | fcntl.LOCK_NB)
            slot = candidate
            break
        except BlockingIOError:
            candidate.close()
    if slot is None:
        time.sleep(0.25)
record = {'event': 'start', 'time': time.time(), 'pid': os.getpid(),
          'model': model, 'reasoning': 'high',
          'endpoint_reviewer': review,
          'prompt_sha256': hashlib.sha256(prompt).hexdigest()}
log = root / '.lake' / 'agent-models.jsonl'
with open(log, 'a') as stream:
    fcntl.flock(stream, fcntl.LOCK_EX)
    stream.write(json.dumps(record) + '\n')
    stream.flush()
try:
    worker_env = dict(os.environ)
    worker_env['LAKE_CONFIG'] = '/home/lazyinspirit/Projects/.foulkes-cache/lake-config.toml'
    worker_env['LAKE_CACHE_DIR'] = '/home/lazyinspirit/Projects/.foulkes-cache/lake-artifacts'
    result = subprocess.run([real, *args], input=prompt, env=worker_env)
    record.update(event='end', time=time.time(), exit_code=result.returncode)
    with open(log, 'a') as stream:
        fcntl.flock(stream, fcntl.LOCK_EX)
        stream.write(json.dumps(record) + '\n')
    raise SystemExit(result.returncode)
finally:
    slot.close()

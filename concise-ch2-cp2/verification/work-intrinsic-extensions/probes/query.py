"""Show a theorem and its assumptions, or trace one dependency in the audited proof graph."""
import argparse
import json
from collections import deque
from pathlib import Path

HERE = Path(__file__).resolve().parent

def index():
    with (HERE / 'declarations.jsonl').open() as f:
        return {row['name']: row for row in map(json.loads, f)}

def walk(rows, start):
    parent = {start: None}
    queue = deque([start])
    while queue:
        here = queue.popleft()
        for dep in rows[here]['uses']:
            if dep not in parent:
                parent[dep] = here
                queue.append(dep)
    return parent

def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('name', nargs='?', default='ExtensionTest.select_extension')
    cli.add_argument('--to', help='show the shortest path to a dependency')
    cli.add_argument('--list', action='store_true', help='list direct dependencies')
    args = cli.parse_args()
    rows = index()
    def resolve(name):
        if name in rows:
            return name
        hits = [key for key in rows if key.endswith('.'+name)]
        if len(hits) != 1:
            cli.error(f'{len(hits)} matches for {name}. Specify one audited name.')
        return hits[0]
    root = resolve(args.name)
    used = walk(rows, root)
    def show(n):
        print(f"{rows[n]['module']}  {n}")
    show(root)
    print(rows[root]['type'])
    print(f"{len(used)} declarations including the root, "
          f"{sum(rows[k]['kind']=='theorem' for k in used)} proofs")
    if args.list:
        for item in rows[root]['uses']:
            show(item)
    if args.to:
        goal = resolve(args.to)
        if goal not in used:
            print('No dependency path')
            return
        path = []
        while goal is not None:
            path.append(goal)
            goal = used[goal]
        for item in reversed(path):
            show(item)

if __name__ == '__main__':
    main()

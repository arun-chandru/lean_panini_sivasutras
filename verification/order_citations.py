"""Order a handwritten numbered bibliography and each citation group by first use.

Run against the main modular TeX file or the released standalone TeX file.
Without --apply the command checks the source; --apply makes the same changes
in place. Reading order follows active TeX inputs. For a typeset release also
check citation annotations in PDF reading order if floats contain citations.
"""
import argparse
from pathlib import Path
import json
import re

TOKEN = re.compile(
    r'\\begin\{(?:verbatim|verbatim\*|lstlisting|minted)\}.*?\\end\{(?:verbatim|verbatim\*|lstlisting|minted)\}'
    r'|\\verb\*?(?P<delimiter>[^a-zA-Z\s]).*?(?P=delimiter)'
    r'|(?<!\\)%[^\n]*'
    r'|\\input\s*\{(?P<include>[^{}]+)\}'
    r'|\\cite\s*(?:\[[^\]]*\]\s*)?\{(?P<keys>[^{}]+)\}',
    re.S,
)
ITEM = re.compile(r'(?m)^\\bibitem\{([^{}]+)\}[ \t]*')
MARKER = re.compile(r'(?ms)^% BEGIN references/bibliography\.tex\r?\n(.*?)^% END references/bibliography\.tex')
VALID_KEY = re.compile(r'[A-Za-z0-9:._-]+')

def read(path):
    return path.read_bytes().decode('utf-8-sig')

def analyze(main):
    main = main.resolve()
    book = main.parent
    texts, groups, locations, references = {}, [], [], []
    def visit(path, parents):
        if path in parents or not path.is_relative_to(book):
            raise ValueError(f'Invalid include {path}')
        source = texts.setdefault(path, read(path))
        if ITEM.search(source):
            references.append(path)
        for token in TOKEN.finditer(source):
            if token['include']:
                child = book / token['include']
                visit((child if child.suffix else child.with_suffix('.tex')).resolve(), (*parents, path))
            elif token['keys']:
                keys = [v.strip() for v in token['keys'].split(',')]
                if not all(VALID_KEY.fullmatch(v) for v in keys):
                    raise ValueError(f'Unrecognized citation at {path}:{source.count(chr(10),0,token.start())+1}')
                groups.append(keys)
                locations.append((path, token.start('keys'), token.end('keys')))
    visit(main, ())
    if len(set(references)) != 1:
        raise ValueError('Expected one active handwritten bibliography')
    target = references[0]
    bibtext = texts[target]
    if target == main:
        mark = MARKER.search(bibtext)
        if not mark:
            raise ValueError('Standalone TeX requires its references/bibliography.tex source markers')
        left, right = mark.span(1)
    else:
        left, right = 0, len(bibtext)
    section = bibtext[left:right]
    items = list(ITEM.finditer(section))
    if not items or section[:items[0].start()].strip():
        raise ValueError('Unexpected text before the first bibliography entry')
    entries = {}
    for i, m in enumerate(items):
        key = m[1]
        if key in entries:
            raise ValueError(f'Duplicate bibliography key {key}')
        stop = items[i+1].start() if i+1 < len(items) else len(section)
        entries[key] = section[m.start():stop].rstrip('\r\n')
    first = list(dict.fromkeys(k for g in groups for k in g))
    missing = set(first)-entries.keys()
    uncited = entries.keys()-set(first)
    if missing or uncited:
        raise ValueError(f'Unresolved keys {sorted(missing)}; uncited entries {sorted(uncited)}')
    rank = {key:i for i,key in enumerate(first, 1)}
    replacements = {p:[] for p in texts}
    changed_groups = 0
    for keys,(path,start,end) in zip(groups,locations):
        ordered = sorted(set(keys), key=rank.__getitem__)
        if ordered != keys:
            replacements[path].append((start,end,','.join(ordered)))
            changed_groups += 1
    if first != list(entries):
        eol = '\r\n' if '\r\n' in section else '\n'
        result = (eol+eol).join(entries[key] for key in first)+eol+eol
        replacements[target].append((left,right,result))
    updates = {}
    for path, edits in replacements.items():
        if edits:
            new = texts[path]
            for start,end,value in sorted(set(edits), reverse=True):
                new = new[:start]+value+new[end:]
            updates[path] = new
    info={'first_use_order':first,'bibliography_entries':len(entries),'citation_groups':len(groups),
          'source_key_occurrences':sum(map(len,groups)),'groups_requiring_changes':changed_groups,
          'bibliography_requiring_reorder':first!=list(entries),'uncited_entries':[],
          'numbered_citation_groups':[sorted(set(rank[k] for k in g)) for g in groups],
          'updated_units':[p.relative_to(book).as_posix() for p in updates]}
    return updates,info

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('main_tex',type=Path)
    p.add_argument('--apply',action='store_true')
    p.add_argument('--report',type=Path)
    args=p.parse_args()
    updates,info=analyze(args.main_tex)
    if args.apply:
        for path, source in updates.items():
            bom=b'\xef\xbb\xbf' if path.read_bytes().startswith(b'\xef\xbb\xbf') else b''
            path.write_bytes(bom+source.encode('utf-8'))
        if analyze(args.main_tex)[0]:
            raise ValueError('Citation ordering failed its idempotence check')
    if args.report:args.report.write_bytes((json.dumps(info,indent=2)+'\n').encode())
    print(f"{info['bibliography_entries']} references, {info['citation_groups']} citation groups, "
          f"{info['groups_requiring_changes']} groups requiring ordering or deduplication.")
    if updates and not args.apply:raise SystemExit(1)

if __name__ == '__main__':
    main()

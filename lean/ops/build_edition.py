"""Reproduce the two edition matrices and their Lean data from separate inputs.

Supply the cited Petersen dissertation PDF. The editorial range file
and spelled sound/marker sequence are read independently from the printed glyphs.
This script never reads Spec.lean. Natural numbers encode positions, not sounds.
"""
from pathlib import Path
import argparse
import csv
import hashlib
import json
import pdfplumber

if not __debug__:
    raise RuntimeError('Run the research checks without Python -O or -OO.')

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / 'sources'
PDF_SHA = '32106c3d075620147854e3b3a184cea98e93bf544ae9a699e985758a4d3f2cbd'

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def clusters(x):
    groups = []
    for v in sorted(set(x)):
        if not groups or v - groups[-1][-1] > 0.5:
            groups.append([])
        groups[-1].append(v)
    return [sum(g) / len(g) for g in groups]

def dump(path, content):
    with path.open('w', encoding='utf-8', newline='\n') as stream:
        stream.write(content)

def js(path, obj):
    dump(path, json.dumps(obj, ensure_ascii=False, indent=2) + '\n')

def read_tsv(path):
    with path.open(encoding='utf-8') as stream:
        return list(csv.DictReader(stream, delimiter='\t'))

def main(pdf, output):
    output.mkdir(parents=True, exist_ok=False)
    output_sources = output / 'sources'
    output_sources.mkdir()
    if sha(pdf) != PDF_SHA:
        raise ValueError('Unexpected source PDF digest')
    with pdfplumber.open(pdf) as body:
        page = body.pages[72]
        width, height = page.width, page.height
        marks = [
            (round(c['x0'], 3), round(c['top'], 3),
             round((c['x0'] + c['x1']) / 2, 3), round((c['top'] + c['bottom']) / 2, 3))
            for c in page.chars if c['text'] == '×'
        ]
    xx = clusters(mark[0] for mark in marks)
    yy = clusters(mark[1] for mark in marks)
    def nearest(centers, position):
        return min(range(len(centers)), key=lambda i: abs(centers[i] - position))
    coordinates = sorted((nearest(yy, top) + 1, nearest(xx, left) + 1, left, top, x, y)
                         for left, top, x, y in marks)
    cells = {(row-1, column-1) for row, column, *_ in coordinates}
    assert (len(xx), len(yy), len(cells), len(coordinates)) == (42, 41, 560, 560)
    def mean(values):
        return round(sum(values) / len(values), 3)
    column_centers = [mean([mark[4] for mark in coordinates if mark[1] == j]) for j in range(1,43)]
    row_centers = [mean([mark[5] for mark in coordinates if mark[0] == i]) for i in range(1,42)]
    for i, j, left, top, x, y in coordinates:
        assert nearest(column_centers, x) + 1 == j and nearest(row_centers, y) + 1 == i
        assert 0 <= left <= x <= width and 0 <= top <= y <= height
    columns = read_tsv(SOURCES / 'sound-columns.tsv')
    rows = read_tsv(SOURCES / 'editorial-intervals.tsv')
    col = [v['iast'] for v in columns]
    lean = {v['iast']:v['lean'] for v in columns}
    assert len(col) == len(set(col)) == len(set(lean.values())) == 42
    assert len(rows) == len({r['key'] for r in rows}) == 41
    word = col + ['h']
    figures = [[s for j,s in enumerate(col) if (i,j) in cells] for i in range(41)]
    edition = []
    for r in rows:
        a,b = int(r['first']),int(r['last'])
        assert 1 <= a <= b <= 43
        edition.append(list(dict.fromkeys(word[a-1:b])))
    # The audited grammar rows originate in Haag/Table A and use-specific Sanskrit
    # evidence. The older range list is now a cross-check, not the editorial input.
    with (SOURCES/'sanskrit_concordance.csv').open(encoding='utf-8', newline='') as stream:
        audited = list(csv.DictReader(stream))
    assert len(audited) == len(rows)
    checked = []
    for i, (card, raw, prior) in enumerate(zip(audited, rows, edition)):
        assert int(card['row_id']) == i+1 and card['key'] == raw['editorial_label']
        assert (int(card['begin']),int(card['end'])) == (int(raw['first']),int(raw['last']))
        yes, no = card['members'].split(), card['nonmembers'].split()
        assert len(yes)==len(set(yes)) and len(no)==len(set(no))
        assert set(yes).isdisjoint(no) and set(yes)|set(no)==set(col)
        assert set(yes)==set(prior) and card['sutra'] and card['deva_anchor_sha256']
        checked.append(yes)
    edition = checked
    literal = read_tsv(SOURCES/'printed-labels.tsv')
    assert [int(r['row']) for r in literal] == list(range(1,42))
    assert all(r['printed_label']==p['roman'] for r,p in zip(rows,literal))
    assert literal[3]['roman'] == literal[4]['roman'] == 'aṆ'
    label_differences = [(i+1, p['roman'], a['spelling']) for i,(p,a) in enumerate(zip(literal,audited)) if p['roman']!=a['spelling']]
    assert label_differences == [(18,'ṇaM','ṅaM'),(28,'bhaŚ','bhaṢ')]
    assert literal[17]['devanagari']=='णम्' and literal[27]['devanagari']=='भश्'
    coordinate_path = output_sources / 'printed-coordinates.json'
    coordinate_header = {
        'source': 'Petersen, dissertation, Fig. 3.4, printed p. 65',
        'pdf_sha256': PDF_SHA, 'pdf_zero_based_page': 72, 'pdfplumber': pdfplumber.__version__,
        'page_size_points': [width, height],
        'coordinate_system': 'PDF points from page top left, x rightward and y downward. Row and column indices start at one.',
        'precision': 'Recorded glyph origins and geometric centers are rounded to 0.001 point.',
        'grid_method': 'Discrete cells use nearest clusters of glyph x0 and top. Each displayed grid center is the mean of the geometric glyph centers on that axis for its row or column.',
        'column_center_x': column_centers, 'row_center_y': row_centers,
        'mark_fields': ['row', 'column', 'glyph_x0', 'glyph_top', 'glyph_center_x', 'glyph_center_y'],
    }
    header = json.dumps(coordinate_header, ensure_ascii=False, indent=2)
    mark_lines = ',\n'.join('    ' + json.dumps(mark) for mark in coordinates)
    dump(coordinate_path, header[:-2] + ',\n  "marks": [\n' + mark_lines + '\n  ]\n}\n')
    figrecords = [dict(row=i+1, label=literal[i]['roman'], devanagari=literal[i]['devanagari'], key=r['key'], sounds=figures[i]) for i,r in enumerate(rows)]
    js(output_sources / 'printed-memberships.json', figrecords)
    diffs = [dict(row=i+1, figure_only=sorted(set(f)-set(e)), editorial_only=sorted(set(e)-set(f))) for i,(f,e) in enumerate(zip(figures,edition)) if set(f)!=set(e)]
    assert len(diffs)==1 and diffs[0]['row']==28 and set(diffs[0]['figure_only'])==set('j b g ḍ d'.split()) and not diffs[0]['editorial_only']
    assert sum(map(len,edition))==555
    head = ['import Spec', '', '/-! Edition data. Reproduce with ops/build_edition.py and the cited PDF. -/', 'set_option autoImplicit false', 'namespace Panini.Project3.Edition', '']
    def constructor_list(xs): return '[' + ', '.join('.'+x for x in xs) + ']'
    head += ['def soundTypes : List Sound := '+constructor_list([v['lean'] for v in columns]), 'def keys : List Key := '+constructor_list([r['key'] for r in rows]), '']
    for name, data in [('editorial',edition), ('printed',figures)]:
        head += ['def '+name+'Row : Key → List Sound']
        for record,members in zip(rows,data):
            head.append('  | .'+record['key']+' => '+constructor_list([lean[s] for s in members]))
        head += ['', 'def '+name+' : Matrix := fun k s => s ∈ '+name+'Row k','']
    head += ['end Panini.Project3.Edition','']
    dump(output/'Edition.lean','\n'.join(head))
    hrows=[i for i,e in enumerate(edition) if 'h' in e]
    five=[i for i,r in enumerate(rows) if r['key'] in {'aM','shaL','aSh','jhaL','yaY'}]
    assert all(set(figures[i])==set(edition[i]) for i in hrows+five)
    js(output_sources/'edition-extraction.json',dict(pdf_sha256=PDF_SHA,pdf_zero_based_page=72,source='Petersen, dissertation, Fig. 3.4, printed p. 65',pdfplumber=pdfplumber.__version__,coordinate_file=coordinate_path.name,coordinate_sha256=sha(coordinate_path),rows=41,columns=42,compared_cells=1722,printed_marks=560,editorial_positive=555,observed_cell_differences=diffs,observed_label_differences=label_differences,h_row_cells=len(hrows)*42,five_row_cells=len(five)*42,marker_and_label_provenance='Printed labels are keyed separately; numeric cross positions cannot determine their spelling.',inputs={p:sha(SOURCES/p) for p in ('sound-columns.tsv','editorial-intervals.tsv','sanskrit_concordance.csv','sanskrit_sources.json','printed-labels.tsv')},generated_lean_sha256=sha(output/'Edition.lean')))
    print('41 x 42 cells, 560 printed and 555 editorial, 5 differences; wrote Edition.lean')

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('pdf',type=Path)
    ap.add_argument('--output-dir',type=Path,required=True,help='New directory for the regenerated Lean and data files')
    args = ap.parse_args()
    main(args.pdf,args.output_dir)

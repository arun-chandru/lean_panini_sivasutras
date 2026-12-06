"""Audit a typeset manuscript's citation numbers, hyperlinks and bibliography.

Run after compiling the standalone TeX to obtain a PDF and its .aux next to it.
Requires Python, pdfplumber and pypdf. The companion order_citations.py provides
the reading-order parser. Numeric mathematical intervals are never classified
as citations; the audit associates each printed number with a citation link.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

import pdfplumber
from pypdf import PdfReader

from order_citations import analyze

def verify(tex, pdf, aux):
    updates, info = analyze(tex)
    if updates:
        raise ValueError('The TeX bibliography or a source citation group is out of order.')
    first = info['first_use_order']
    index = {k:i for i,k in enumerate(first,1)}
    expected = info['numbered_citation_groups']
    aux_text = aux.read_text(encoding='utf-8')
    aux_groups = [[index[k.strip()] for k in g.split(',')] for g in re.findall(r'\\citation\{([^}]+)\}',aux_text)]
    aux_bib = re.findall(r'\\bibcite\{([^{}]+)\}\{(\d+)\}',aux_text)
    if [n for group in aux_groups for n in group] != [n for group in expected for n in group] or aux_bib != [(k,str(i)) for k,i in index.items()]:
        raise ValueError('A compiled citation group or bibliography label differs from first use.')
    doc = PdfReader(pdf)
    seen, companions = [], []
    with pdfplumber.open(pdf) as layout:
        for page_num,(page,glyph_page) in enumerate(zip(doc.pages,layout.pages),1):
            lines = {}
            links = []
            for a in page.get('/Annots',[]):
                obj = a.get_object()
                key = str(obj.get('/A',{}).get('/D',''))
                if not key.startswith('cite.'):
                    continue
                key = key[5:]
                if key not in index or 'cite.'+key not in doc.named_destinations:
                    raise ValueError(f'Unknown PDF reference {key} on page {page_num}')
                x0,y0,x1,y1 = map(float,obj['/Rect'])
                links.append((-round(y1,1),x0,x1,y0,y1,key))
            chars = glyph_page.chars if links else []
            for _,x0,x1,y0,y1,key in sorted(links):
                match = [c for c in chars if x0<=(c['x0']+c['x1'])/2<=x1 and y0<=(c['y0']+c['y1'])/2<=y1 and re.fullmatch(r'\d',c['text'])]
                match.sort(key=lambda c:c['x0'])
                actual = ''.join(c['text'] for c in match)
                if actual!=str(index[key]):
                    raise ValueError(f'Page {page_num}: {key} links the printed number {actual}, expected {index[key]}')
                mid=(match[0]['y0']+match[0]['y1'])/2
                linekey=round(mid,1)
                if linekey not in lines:
                    lines[linekey]=sorted((c for c in chars if abs((c['y0']+c['y1'])/2-mid)<.75 and c['text'].strip()),key=lambda c:c['x0'])
                line=lines[linekey]
                lead=next(i for i,c in enumerate(line) if c is match[0])
                tail=next(i for i,c in enumerate(line) if c is match[-1])
                adjacent=(line[lead-1]['text'] if lead else '',line[tail+1]['text'] if tail+1<len(line) else '')
                seen.append(index[key]);companions.append((page_num,key,*adjacent))
            glyph_page.close()
    flattened=[v for group in expected for v in group]
    if seen != flattened:
        raise ValueError('PDF citation link order differs from the compiled source reading order.')
    current=0
    for group in expected:
        if not group or group!=sorted(set(group)): raise ValueError(f'Nonascending group {group}')
        for i,num in enumerate(group):
            page_num,key,before,after=companions[current];current+=1
            if i==0 and before!='[':raise ValueError(f'Opening citation bracket at {key} on page {page_num}: {before!r}')
            if after!=(']' if i==len(group)-1 else ','):
                raise ValueError(f'Citation separator or bracket at {key} on page {page_num}: {after!r}')
    if list(dict.fromkeys(seen)) != list(range(1,len(first)+1)): raise ValueError('Physical first appearances do not form a consecutive sequence.')
    ref_pages=[doc.get_destination_page_number(doc.named_destinations['cite.'+k])+1 for k in first]
    if ref_pages != sorted(ref_pages): raise ValueError('Printed bibliography entry positions are out of numerical order.')
    refs=doc.named_destinations
    positions=[(doc.get_destination_page_number(refs['cite.'+k]),-float(refs['cite.'+k].top)) for k in first]
    if positions!=sorted(positions):raise ValueError('References are physically out of order within a bibliography page.')
    words={}
    with pdfplumber.open(pdf) as layout:
        for k,number in index.items():
            dest=refs['cite.'+k];page_id=doc.get_destination_page_number(dest)
            if page_id not in words:
                page=layout.pages[page_id]
                words[page_id]=[(w['text'],float(w['x0']),float(w['top'])) for w in page.extract_words() if re.fullmatch(r'\[\d+\]',w['text'])]
                page.close()
            y=float(doc.pages[page_id].mediabox.height)-float(dest.top)
            visible=[label for label,x,top in words[page_id] if abs(x-float(dest.left))<10 and 0<=top-y<24]
            if visible!=[f'[{number}]']: raise ValueError(f'Printed bibliography label for {k} is {visible}, expected [{number}]')
    return {'visible_bibliography_labels_checked':len(first),'schema':1,'first_use_order':first,'citations_checked':len(expected),'individually_linked_numbers_checked':len(seen),'bibliography_labels_checked':len(first),'uncited_entries':[],'numbered_citation_groups':expected,'first_bibliography_physical_page':ref_pages[0],'last_bibliography_physical_page':ref_pages[-1],'all_printed_groups_sorted_and_deduplicated':True,'visible_numbers_match_each_link_and_aux_record':True,'separators_and_brackets_verified_on_page':True,'physical_first_use_order_matches_reference_order':True,'tex_sha256':hashlib.sha256(tex.read_bytes()).hexdigest(),'pdf_sha256':hashlib.sha256(pdf.read_bytes()).hexdigest()}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('tex',type=Path);p.add_argument('pdf',type=Path);p.add_argument('aux',type=Path)
    p.add_argument('--report',type=Path)
    args=p.parse_args();out=verify(args.tex,args.pdf,args.aux)
    if args.report:args.report.write_bytes((json.dumps(out,indent=2)+'\n').encode())
    print(f"Verified {out['bibliography_labels_checked']} references, {out['citations_checked']} printed citation groups and {out['individually_linked_numbers_checked']} individually linked citation numbers.")

if __name__=='__main__':
    main()

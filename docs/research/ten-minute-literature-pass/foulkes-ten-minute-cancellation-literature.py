#!/usr/bin/env python3
"""Reproduce primary-source downloads/extractions and the dimension obstruction.
No mathematical rank tests; no remote writes; all output is scratch.
"""
from pathlib import Path
import hashlib,json,urllib.request
import fitz
from math import comb
SOURCES={
 'bz':'https://pages.uoregon.edu/arkadiy/braidedsymmextalg.pdf',
 'zwick':'https://arxiv.org/pdf/1009.2931',
 'crystals':'https://arxiv.org/pdf/2412.15006',
 'cluster':'https://arxiv.org/pdf/2608.00963v2',
 'bgg':'https://pure.mpg.de/rest/items/item_3431846_3/component/file_3432700/content',
 'iqs':'https://www.cmi.ac.in/~kv/IQS.pdf'}
def main():
 manifest={}
 for tag,url in SOURCES.items():
  p=Path('/tmp/foulkes-ten-minute-'+tag+'.pdf')
  if not p.exists():p.write_bytes(urllib.request.urlopen(url,timeout=60).read())
  doc=fitz.open(p)
  txt='\n'.join('\n=== PDF PAGE %s ===\n%s'%(i+1,x.get_text()) for i,x in enumerate(doc)).replace('\x00','')
  Path('/tmp/foulkes-ten-minute-'+tag+'.txt').write_text(txt)
  manifest[tag]={'url':url,'pdf':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'pages':len(doc)}
 manifest['exact_dimension_comparisons']={
 'a4_b3':{'braided':sum(12-4*i+1 for i in range(4)),'classical':comb(7,3)},
 'a4_b4':{'braided':sum(16-4*i+1 for i in range(5)),'classical':comb(8,4)}}
 Path('/tmp/foulkes-ten-minute-source-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
 print(json.dumps(manifest,indent=2))
if __name__=='__main__':main()

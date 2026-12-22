# Extract the numerical critical radii of Appendix A of arXiv:2302.12950 as lines "n r".
# Authors: Eric Vergo, Claude
# usage: python3 extract_table.py 2302.12950v1.pdf > data/paper-table.txt   (needs pypdf)
import re, sys
from pypdf import PdfReader
t = '\n'.join(p.extract_text() for p in PdfReader(sys.argv[1]).pages)
d = {}
for m in re.finditer(r'\b(\d{1,3})\s+(\d\.\d{6})\b', t[t.rfind('Appendix A'):t.rfind('Appendix B')]):
    d.setdefault(int(m[1]), m[2])
for n in sorted(d): print(n, d[n])

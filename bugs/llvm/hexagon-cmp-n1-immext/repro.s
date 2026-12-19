	.text
	.globl f
f:
	{ p0 = cmp.eq(r1,#-1); if (p0.new) jump:nt ##0x12345678 }
	{ p0 = cmp.eq(r1,#0);  if (p0.new) jump:nt ##0x12345678 }
	{ p1 = cmp.eq(r1,#-1); if (!p1.new) jump:t ##0x12345678 }
	{ p0 = cmp.gt(r2,#-1); if (p0.new) jump:nt ##0x12345678 }
	{ p0 = cmp.gt(r2,#-1); if (p0.new) jump:nt 0x40 }
	{ r1 = r0
	  if (cmp.eq(r1.new,#-1)) jump:nt ##0x12345678 }
	{ jumpr r31 }

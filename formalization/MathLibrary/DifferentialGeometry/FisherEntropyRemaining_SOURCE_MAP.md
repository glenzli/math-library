# Exercise 49.1 — actual future Fisher integral and entropy decrease

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03; chapter49 lines158–162, answer2461–2465, context5–30/32–71/75–88.

完整原练习49.1及原配答只求数值和未来积分，原题先行(49.3)真实导数关系与(49.6)真实信息相对衰减作为显式已有教材结论输入；I(0)=8,K=2、I非负和可测，从(49.6)得到实际点态包络，在无限实时间Ioi 1上由可积指数包络证明真实I可积并单调积分，直接复用Mathlib实际不定上限指数积分，精确计算2e^-4；由实际HasDerivAt E(-I)和真实可积性证明极限存在、严格FTC等式 E(1)-lim E=∫_1^∞ I，不预设目标积分等式，再依据§49.3已知平衡E→0得到真实残余熵值不等式。未声称一般多图热流构造、(49.3)/(49.6)的全量几何推导或谱理论已形式化。

Exact source SHA256: 056a37758886abce35c9f587043443c64e25d5af8391780965244c462378dfde

Exact answer SHA256: e0b2a2f838273ff7a1499d3bcbcf2cd459bf5301123dd0e676e49df4651fec92

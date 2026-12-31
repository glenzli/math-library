# Exercise 50.4 — actual weighted flat cylinder cut and radial distribution jump

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03; chapter50 lines181–185, answer2511–2515, context5–34/104–126.

原50.4及配答，复用已验任意正周长真实商圆柱实际长度/距离/cutTime（CylinderVolume），不重新证明/不单独重复计已证cutTime；使用已验真实局部等距覆盖与实际polarJac行列式，构造真实加权径向Jacobian exp(-f)*t，并以真实cutTime截断，切割点的取值不影响Lebesgue分布。定义实际分布导数在任意实C¹测试的积分配对 -∫ J̃ φ′，有限cut用FTC积分分部精确得到 exp(-f)[∫_0^c φ−cφ(c)]；负Dirac系数验证非负测试项非正，严格正测试时严格。无限cut用真实紧支撑函数导数与半无限区间FTC证终点项零。常权任意实f，单位权f=0精确-cδc。a=0与a≠0全部分支、真实原切割时刻c=L/(2|a|)，仅局部平坦圆柱原题，不冒认一般流形切割弱比较。

Exact source SHA256: 6777dc9ddcb3be747e971b59ea90591cf1a239578f77b1146d3b3689a0aa7eff

Exact answer SHA256: ee85558a5b95312376089d6a6af1f3f09fa9651566cae47a8af396bdd14e5199

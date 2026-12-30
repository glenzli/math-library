# Exercise 42.4 — actual cone path radial minimum from explicit source equations

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03; chapter42 lines144–148, answer2207–2211, context5–14 and97–114.

完整原题与配答的条件性推导。实际C²路径(r,y)取值于正半轴乘任意切片黎曼流形，切片真实mfderiv经已证曲线商切空间线性等价读取实际速度，令|y′|_h取真实双线性度量平方根。在切空间的实际径向、切片分量上读取g=dr²+r²h，证明速度平方确为r′²+r²|y′|²，明确采用题目指示的前置源方程(42.5)的实际径向分量、42.3已写明的守恒角动量与真实单位速（不是把待证结论直接当假设；不声称已独立证明一般多图翘曲积联络）。严格得到(42.6)在f=r时的表达，实际任意时刻由非负平方得r≥ℓ。任意等号点r=ℓ得到r′=0、|y′|=1/ℓ与r″=1/ℓ>0；使用Mathlib真实导数正值处符号定理及原径向界，证明在邻域除该点外r>ℓ，即原配答的严格局部最小。没有增加切片维数/曲率/图域限制；不声称42.1/42.3前置一般定理已经形式化。

Exact source SHA256: 0d633cfbef097e8f64f27576d94f323ba586bccfabc22f7cbe128fc9f907cff1

Exact paired answer SHA256: e762b96844ef115425dc1806e3ca9eecd9d2baedc38144de24f7bec43cd5cb77

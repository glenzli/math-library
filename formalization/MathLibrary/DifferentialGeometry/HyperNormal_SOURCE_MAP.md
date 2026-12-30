# Exercise 36.1 — actual hyperbolic normal Jacobi evolution

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03; chapter36 lines120–124, answer1951–1955, context5–19,29–43,45–62. Actual scalar normal Jacobi factor and derivative, strict Riccati and two precise initial curvatures.

完整原题和配答：从原文s_c的负曲率sqrt公式出发，真实普通导数定义k=s′并精确得到s=sinh、k=cosh；h=k−κs为真实函数，复用已独立验证的RiccatiConstant实际常系数Jacobi初值存在/唯一 theorem，不重复验证已知标准Mathlib双曲恒等式。真实h′和h″由Mathlib的实际导数求出，形系数严格定义为−h′/h而非独立假定，通过实际商函数导数证明任意非零点的Riccati方程−1+κ(t)^2。两指定初值分别得到cosh、负tanh及−1/cosh²导数、exp(−t)、恒一及零导数，并以真实严格单调性、处处正性证明正向局部横向膨胀/收缩且无该方向标量退化。原题仅演化一个初始主方向，不把标量非零当作一般超曲面法指数映射的全局正则/单射证据。

Exact source SHA256: 9ba1b4058e7634c342b0f21573dc1d2ef2500a59b10c4eaf01f9dc3dd78ca57f

Exact paired answer SHA256: e5340057fbfa528a2bb404c02a54ab87d74af4aa107db537371d1a1feec1630a

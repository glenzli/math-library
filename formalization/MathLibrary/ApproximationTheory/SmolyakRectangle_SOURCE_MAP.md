# Approximation theory — Ch.71 rectangular telescoping and integral

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent source lines82–94. Earlier §71.2 absolute summability reused, no double count.

- h-52a8c599f768d3e2: 张量矩形所有差值对任意实际函数精确望远镜为直接矩形梯形网格采样；非零多频模式最终消失、零频始终为一，mixed Fourier 绝对可和系数主控逐项取极限；真实归一盒积分等于全部张量差值绝对可和总和。 将每层采样权重零延拓至共同嵌套网格，各方向精确望远镜；交换有限求和及乘积而非抽象张量。对实际有限采样的 Fourier 展开应用 Mathlib Tannery 主控收敛和矩形 Finset cofinal 性，已有系数绝对可和和积分零频严格复用。

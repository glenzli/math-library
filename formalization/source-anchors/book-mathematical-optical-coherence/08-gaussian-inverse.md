# 中心二维 Gaussian 真概率密度的逆 Fourier

命题 #h-1e44036e4dfa7c79（源式 11.5）：实二维中心联合 Gaussian 概率测度的实际二阶矩为 $A'>0,B',C'$，$\Delta=A'C'-B'^2>0$。令 $V=A'$、$a=\Delta/A'$、$\beta=B'/A'$。该测度等于独立实 Gaussian $N(0,V),N(0,a)$ 经 $(U,Z)\mapsto(U,\beta U+Z)$ 的推前；密度严格为 $g(u,p)=\mathrm{pdf}_{0,V}(u)\mathrm{pdf}_{\beta u,a}(p)$。取总量参数 $T>0$，对实际密度作角频率反变换，
$$
T\int_{\mathbb R}e^{ipv}g(u,p)\,dp=\frac{T}{\sqrt{2\pi A'}}\exp\left[-\frac{u^2}{2A'}-\frac{\Delta v^2}{2A'}+i\frac{B'}{A'}uv\right].
$$
证明基于真正的联合 Gaussian 测度/矩/协方差及唯一性和一维 Gaussian 特征函数积分，并非先假定待证矩阵。若另有 $\Delta\ge1/4$，该反变换确实等于上一节真实联合平方可积复 Gaussian 场之协方差核，其中 $s=\sqrt{A'}$、峰值 $I_0=T/\sqrt{2\pi A'}$、$r=(\Delta-1/4)/A'\ge0$。若严格大于 $1/4$ 则 $\ell=\sqrt{A'/(\Delta-1/4)}$，$r=1/\ell^2$，$\ell/s=1/\sqrt{\Delta-1/4}$；等于 $1/4$ 则 $r=0$ 对应无限相干尺度。不主张由实际 Fourier 演化推出一般剪切的结论。

习题 #h-1524d5e15b3b3720（源练习 11.3）：取实际中心联合 Gaussian 协方差条目 $A'=4,B'=2,C'=2$，按上述 Fourier 逆变换求协方差核、数学相干尺度与二次相位系数。

解答 #h-1d5cd388df2991db（对应 @h-1524d5e15b3b3720）：$\Delta=4$、$s=2$、$\beta=1/2$、$r=15/16$，真实逆变换与协方差积分核相同，等于 $T\exp[-u^2/8-v^2/2+iuv/2]/\sqrt{8\pi}$。强度包络的差变量系数是 $1/32$；额外二次衰减系数 $1/2-1/32=15/32$，所以 $\ell=\sqrt{16/15}$，且相位系数 $1/2$；实际生成场的协方差矩阵也确为输入。没有假定一般动态传播。

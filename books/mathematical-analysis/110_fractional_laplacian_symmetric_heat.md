# 第一百一十章 分数 Laplace 算子的对称奇异积分与热半群表示

第108章从平方差的积分得到分数 Sobolev 能量的准确 Fourier 表示。与普通 Dirichlet 能量对应的算子是负 Laplace 算子类似，这个分数能量也有一个由 Fourier 乘子定义的非局部算子。本章进一步将算子本身表示成空间差分的积分；与能量的非负被积函数不同，一阶差分可能在原点不绝对可积，因此必须明确对称主值或二阶差分的作用。我们还将通过普通热半群构造同一个分数算子，并核对两个表达的常数和边界性质。

## 110.1 乘子定义和对称差分

固定 $d\ge1$、$0<s<1$，采用第108章酉 Fourier 变换。对 Schwartz 函数 $u$，定义非负分数 Laplace 算子 $L_s=(-\Delta)^s$：
$$
\widehat{L_s u}(\xi)=|\xi|^{2s}\widehat u(\xi).
$$
右边属于 $L^1\cap L^2$，定义连续且平方可积的逆变换。记第108章常数
$$
C_{d,s}=\int_{\mathbb R^d}\frac{2(1-\cos h_1)}{|h|^{d+2s}}dh
=\frac{2\pi^{d/2}\Gamma(1-s)}{4^ss\Gamma(d/2+s)} .
$$
我们将证明
$$
\boxed{L_s u(x)=\frac1{C_{d,s}}\int_{\mathbb R^d}
\frac{2u(x)-u(x+h)-u(x-h)}{|h|^{d+2s}}dh.}
$$
右侧积分绝对收敛：小 $|h|$ 时二阶 Taylor 的线性项相消，分子模至多 $\sup\|D^2u\||h|^2$；大 $|h|$ 时它至多 $4\|u\|_\infty$。与第108章相同的径向积分分别在 $s<1$ 和 $s>0$ 时有限，且这两个上界与 $x$ 无关，故所得函数连续（支配收敛）。

为严格传递 Fourier 变换，也可先把积分看成 $L^2_x$ 的 Bochner 积分。沿线两次积分或 Taylor 余项公式给二阶平移差的 $L^2$ 范数 $\le C_d |h|^2\sum_{i,j}\|\partial_i\partial_j u\|_2$，大 $|h|$ 时范数 $\le4\|u\|_2$，因此按上述核权可积。Fourier 作为 $L^2$ 有界线性算子可与之交换；或先在 $\epsilon<|h|<R$ 上交换再用 $L^2$ 收敛。傅里叶乘子为
$$
\frac1{C_{d,s}}\int_{\mathbb R^d}
\frac{2-e^{ih\cdot\xi}-e^{-ih\cdot\xi}}{|h|^{d+2s}}dh
=|\xi|^{2s},
$$
最后是第108章的旋转伸缩计算。故两者在 $L^2$ 中相等，由各自连续性便处处相等。

## 110.2 主值形式与非局部最大值性质

对 $\epsilon>0$，区域 $|h|>\epsilon$ 关于原点对称，所以绝对可积的截断一阶差满足
$$
2\int_{|h|>\epsilon}\frac{u(x)-u(x+h)}{|h|^{d+2s}}dh
=\int_{|h|>\epsilon}\frac{2u(x)-u(x+h)-u(x-h)}{|h|^{d+2s}}dh .
$$
由对称二阶差的可积性令 $\epsilon\downarrow0$，得到
$$
\boxed{L_su(x)=\frac{2}{C_{d,s}}\operatorname{PV}
\int_{\mathbb R^d}\frac{u(x)-u(y)}{|x-y|^{d+2s}}dy.}
$$
这里 $\operatorname{PV}$ 指以中心 $x$ 挖掉球 $\{|x-y|\le\epsilon\}$ 后取极限。若 $s<1/2$，一阶差小距离为 $O(|x-y|)$，径向积分 $\int_0^1r^{-2s}dr$ 有限，通常积分便绝对收敛。若 $s\ge1/2$ 且某一实值光滑函数在 $x$ 的梯度非零，由 Taylor 展开可在围绕梯度的方向锥上找常数 $c>0$ 使充分小的 $h$ 满足 $|u(x+h)-u(x)|\ge c|h|$；对该方向锥积分即见绝对值积分发散。所以在高阶区间不能忽略主值或用非对称截断随意定义算子。

若实值 Schwartz 函数在 $x_0$ 达到全局最大值，则对每个 $h$ 有 $2u(x_0)-u(x_0+h)-u(x_0-h)\ge0$，由对称式得 $L_su(x_0)\ge0$。若 $u$ 不恒为常数，存在开集严格小于最大值，对该开集对应的差分积分严格正，故 $L_su(x_0)>0$。这是负 Laplace 符号下的非局部最大值性质；它要求全局最大值，而不仅是一个局部最大值，因为核同时比较远处函数值。

## 110.3 双线性能量与尺度

对 Schwartz 函数 $u,v$，Plancherel 和第108章（可用极化恒等式推广到双线性）给
$$
\boxed{\int_{\mathbb R^d}\overline v L_su\,dx=
\frac1{C_{d,s}}\int\!\!\int
\frac{(\overline v(x)-\overline v(y))(u(x)-u(y))}{|x-y|^{d+2s}}dx\,dy.}
$$
也可直接证明：先对 $|x-y|>\epsilon$ 的主值形式积分，使用交换 $x,y$ 将两式平均，得到差分乘积及因子 $1/2$；与主值常数 $2/C_{d,s}$ 相抵。再由 Cauchy–Schwarz 及第108章两个能量有限，差分乘积绝对可积，令截断趋零即可。此恒等式使 $L_s$ 在该类上自伴意义对称且非负，因为取 $v=u$ 得 $[u]_{s,2}^2/C_{d,s}\ge0$。算子在 $L^2$ 上的非负自伴实现是自变量 Fourier 侧的实非负乘法算子，定义域为 $\{u\in L^2:|\xi|^{2s}\widehat u\in L^2\}$（这是闭的、稠密定义的自伴乘法算子，由乘法算子的标准谱理论可知）。本章的奇异积分等式先在 Schwartz 上证明，不自动要求整个定义域上的每一点有主值。

对于 $u_\lambda(x)=u(\lambda x)$，$\lambda>0$，直接在对称积分中置 $h'= \lambda h$，得
$$
L_s u_\lambda(x)=\lambda^{2s}(L_su)(\lambda x).
$$
这与 Fourier 乘子阶 $2s$ 相符，也解释其为何是分数阶导数而非一般平滑积分算子。

## 110.4 热半群的 Gamma 积分

令 $P_tu=G_t*u$，其中 $G_t(x)=(4\pi t)^{-d/2}e^{-|x|^2/(4t)}$，$P_t$ 的 Fourier 乘子为 $e^{-t|\xi|^2}$。对任意 $\lambda\ge0$，
$$
\lambda^s=\frac{s}{\Gamma(1-s)}\int_0^\infty (1-e^{-t\lambda})\frac{dt}{t^{1+s}}.
$$
当 $\lambda=0$ 直接成立；当 $\lambda>0$ 置 $r=t\lambda$，积分常数由第108章相同的 Gamma 分部积分为 $\Gamma(1-s)/s$。对 Schwartz $u$，$\|u-P_tu\|_2\le t\|\Delta u\|_2$，因为 $|1-e^{-t|\xi|^2}|\le t|\xi|^2$；另一方面 $\|u-P_tu\|_2\le2\|u\|_2$，故 Bochner 积分在零、无穷两端均存在。应用 Fourier 与上面的标量恒等式，得到
$$
\boxed{L_s u=\frac{s}{\Gamma(1-s)}
\int_0^\infty(u-P_tu)\frac{dt}{t^{1+s}}.}
$$
如果希望直接恢复空间奇异核，可利用 Gaussian 的偶性，
$$
u-P_tu=\frac12\int G_t(h)\big(2u(x)-u(x+h)-u(x-h)\big)dh .
$$
对 $h\ne0$ 的正核积分换元 $r=|h|^2/(4t)$，得到
$$
\int_0^\infty G_t(h)t^{-1-s}dt
=\frac{4^s\Gamma(d/2+s)}{\pi^{d/2}|h|^{d+2s}}.
$$
因此按二阶差的绝对估计用 Fubini 可交换时空积分，乘上 $s/(2\Gamma(1-s))$ 恰得对称积分中的 $1/C_{d,s}$。如此两种构造的常数完全吻合。通过 Fourier 支配收敛还得对 Schwartz $u$，$s\uparrow1$ 时 $L_su\to-\Delta u$ 于 $L^2$，$s\downarrow0$ 时 $L_su\to u$ 于 $L^2$（$\xi=0$ 单点不影响积分）；它们的统一高频支配可用 $(1+|\xi|^2)|\widehat u|$ 的平方积分。

## 习题

<div data-mb-exercise="ch110-ex01">

用二阶差分的绝对收敛及 Fourier 旋转伸缩证明分数 Laplace 算子的对称积分式。

</div>
<div data-mb-exercise="ch110-ex02">

推导主值式，说明为何 $s<1/2$ 可绝对积分，而梯度非零且 $s\ge1/2$ 时一般不行。证明非局部最大值性质。

</div>
<div data-mb-exercise="ch110-ex03">

证明双线性能量公式及尺度律，核对系数 $1/C_{d,s}$ 与主值系数的差别。

</div>
<div data-mb-exercise="ch110-ex04">

通过 Gamma 分部积分证明热半群表示，并直接将时间积分的 Gaussian 核还原为对称奇异积分常数。

</div>
<div data-mb-exercise="ch110-ex05">

对 Schwartz 函数证明 $s\downarrow0$、$s\uparrow1$ 时两个 $L^2$ 算子极限，并在 $d=1,s=1/2$ 时求主值系数。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十章)

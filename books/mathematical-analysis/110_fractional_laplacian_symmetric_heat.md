# 第一百一十章　分数 Laplace 算子的奇异积分与热半群表示

本章由第108章的分数阶 Sobolev 能量引入 Fourier 乘子算子 $(-\Delta)^s$，建立其对称差分积分及主值积分表示。由于一阶差分在奇点附近未必绝对可积，需要区分二阶差分与对称主值。最后通过热半群给出同一算子的积分公式，计算相应归一化常数及端点极限。

## 110.1　Fourier 乘子与对称差分表示

固定 $d\ge1$、$0<s<1$，采用第108章酉 Fourier 变换。对 Schwartz 函数 $u$，定义分数 Laplace 算子（非负指其 $L^2$ 二次型非负，而非逐点保序） $L_s=(-\Delta)^s$：
$$
\widehat{L_s u}(\xi)=|\xi|^{2s}\widehat u(\xi).
$$
右边属于 $L^1\cap L^2$，定义连续且平方可积的逆变换。记第108章常数
$$
C_{d,s}=\int_{\mathbb R^d}\frac{2(1-\cos h_1)}{|h|^{d+2s}}dh
=\frac{2\pi^{d/2}\Gamma(1-s)}{4^ss\Gamma(d/2+s)} .
$$
下面证明
$$
\boxed{L_s u(x)=\frac1{C_{d,s}}\int_{\mathbb R^d}
\frac{2u(x)-u(x+h)-u(x-h)}{|h|^{d+2s}}dh.}
$$
右侧积分绝对收敛：当 $|h|$ 较小时Taylor 展开的线性项相消，分子模至多 $\sup\|D^2u\||h|^2$；当 $|h|$ 较大时它至多 $4\|u\|_\infty$。与第108章相同的径向积分分别在 $s<1$ 和 $s>0$ 时有限，且这两个上界与 $x$ 无关，故所得函数连续（支配收敛）。

为证明 Fourier 乘子恒等式，将积分视为 $L^2_x$ 的 Bochner 积分。由沿线积分或 Taylor 积分余项公式得二阶平移差的 $L^2$ 范数 $\le C_d |h|^2\sum_{i,j}\|\partial_i\partial_j u\|_2$，当 $|h|$ 较大时范数 $\le4\|u\|_2$，因此二阶差分的 $L^2$ 范数关于核权可积。Fourier 作为 $L^2$ 有界线性算子可与之交换；或先在 $\epsilon<|h|<R$ 上交换再用 $L^2$ 收敛。Fourier 乘子为
$$
\frac1{C_{d,s}}\int_{\mathbb R^d}
\frac{2-e^{ih\cdot\xi}-e^{-ih\cdot\xi}}{|h|^{d+2s}}dh
=|\xi|^{2s},
$$
最后一步使用第108章的旋转与尺度变换。这里可先对截断核计算逐频乘子，再令 $\epsilon\downarrow0$、$R\uparrow\infty$；非负乘子积分由单调收敛得到所示极限，且其乘以 $\widehat u$ 由 $|\xi|^{2s}|\widehat u|$ 控制，故同时在 $L^2$ 中收敛。截断空间积分又因前述一致于 $x$ 的界而一致收敛到原积分，故其逐点极限与 $L^2$ 极限几乎处处一致。故两者在 $L^2$ 中相等，由两函数的连续性得到逐点等式。

## 110.2　主值积分及非局部最大值性质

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
这里 $\operatorname{PV}$ 指排除以 $x$ 为中心的球 $\{|x-y|\le\epsilon\}$ 后取极限。若 $s<1/2$，一阶差分在原点附近为 $O(|x-y|)$，径向积分 $\int_0^1r^{-2s}dr$ 有限，故通常积分绝对收敛。若 $s\ge1/2$ 且某一实值光滑函数在 $x$ 的梯度非零，由 Taylor 展开可在沿梯度的方向锥内选取常数 $c>0$ 使充分小的 $h$ 满足 $|u(x+h)-u(x)|\ge c|h|$；在该方向锥内对绝对值积分即得发散。所以在高阶区间必须指定主值的截断方式，不能直接使用未证收敛的绝对积分。

若实值 Schwartz 函数在 $x_0$ 达到全局最大值，则对每个 $h$ 有 $2u(x_0)-u(x_0+h)-u(x_0-h)\ge0$，由对称式得 $L_su(x_0)\ge0$。若 $u$ 不恒为常数，存在开集严格小于最大值，对该开集对应的差分积分严格正，故 $L_su(x_0)>0$。这称为非负分数 Laplace 算子的最大值性质；它要求全局最大值条件，局部最大值不能控制远处的差分符号。

## 110.3　能量内积与缩放关系

对 Schwartz 函数 $u,v$，Plancherel 和第108章（对复值函数可用极化恒等式得到内积形式）给
$$
\boxed{\int_{\mathbb R^d}\overline v L_su\,dx=
\frac1{C_{d,s}}\int\!\!\int
\frac{(\overline v(x)-\overline v(y))(u(x)-u(y))}{|x-y|^{d+2s}}dx\,dy.}
$$
也可直接证明此式。先对 $|x-y|>\epsilon$ 的截断表达式积分；截断核关于差变量属于 $L^1$，由 $u,v\in L^2$、平移等距和 Cauchy–Schwarz 不等式可知配对积分绝对可积。交换 $x,y$ 后将两式平均，得到差分乘积及因子 $1/2$；与主值常数 $2/C_{d,s}$ 相抵。再由 Cauchy–Schwarz 不等式及第108章的能量有限性，差分乘积绝对可积，令截断趋零即可。此恒等式表明 $L_s$ 在该类上关于复 $L^2$ 内积对称且非负，因为取 $v=u$ 得 $[u]_{s,2}^2/C_{d,s}\ge0$。该算子在 $L^2$ 上的非负自伴实现通过 Fourier 变换与实值非负乘法算子酉等价，定义域为 $\{u\in L^2:|\xi|^{2s}\widehat u\in L^2\}$（这是闭的、稠密定义的自伴乘法算子，由乘法算子的标准谱理论可知）。本章的奇异积分等式先在 Schwartz 上证明，不由此断言定义域中的一般函数处处具有主值。

对于 $u_\lambda(x)=u(\lambda x)$，$\lambda>0$，直接在对称积分中置 $h'= \lambda h$，得
$$
L_s u_\lambda(x)=\lambda^{2s}(L_su)(\lambda x).
$$
这与 Fourier 乘子的齐次阶数 $2s$ 一致。

## 110.4　热半群积分及端点极限

令 $P_tu=G_t*u$，其中 $G_t(x)=(4\pi t)^{-d/2}e^{-|x|^2/(4t)}$，$P_t$ 的 Fourier 乘子为 $e^{-t|\xi|^2}$。对任意 $\lambda\ge0$，
$$
\lambda^s=\frac{s}{\Gamma(1-s)}\int_0^\infty (1-e^{-t\lambda})\frac{dt}{t^{1+s}}.
$$
当 $\lambda=0$ 直接成立；当 $\lambda>0$ 置 $r=t\lambda$，由第108章所用的 Gamma 分部积分得积分常数 $\Gamma(1-s)/s$。对 $t>0$ 与 Schwartz 函数 $u$，$\|u-P_tu\|_2\le t\|\Delta u\|_2$，因为 $|1-e^{-t|\xi|^2}|\le t|\xi|^2$；另一方面 $\|u-P_tu\|_2\le2\|u\|_2$，故相应 Bochner 积分在零点和无穷远处均收敛。应用 Fourier 与上面的标量恒等式，得到
$$
\boxed{L_s u=\frac{s}{\Gamma(1-s)}
\int_0^\infty(u-P_tu)\frac{dt}{t^{1+s}}.}
$$
利用高斯热核的偶性，可由热半群公式直接恢复空间奇异核，
$$
u-P_tu=\frac12\int G_t(h)\big(2u(x)-u(x+h)-u(x-h)\big)dh .
$$
对 $h\ne0$ 的正核积分换元 $r=|h|^2/(4t)$，得到
$$
\int_0^\infty G_t(h)t^{-1-s}dt
=\frac{4^s\Gamma(d/2+s)}{\pi^{d/2}|h|^{d+2s}}.
$$
因此按二阶差的绝对估计用 Fubini 可交换时空积分：对固定 $x$，先积非负核与差分绝对值，结果有限，且界与 $x$ 无关。二阶差分的逐点积分表示与第110.1节的连续 $L^2$ 代表元一致，乘上 $s/(2\Gamma(1-s))$ 恰得对称积分中的 $1/C_{d,s}$。因此两种积分表示的归一化常数一致。通过 Fourier 支配收敛还得对 Schwartz $u$，$s\uparrow1$ 时 $L_su\to-\Delta u$ 于 $L^2$，$s\downarrow0$ 时 $L_su\to u$ 于 $L^2$（$\xi=0$ 单点不影响积分）；可取同一支配函数 $(1+|\xi|^2)|\widehat u|$，其平方可积。

## 110.5　习题

<div data-mb-exercise="ch110-ex01">

**习题 110.1（对称差分表示）。** 用二阶差分的绝对收敛及 Fourier 旋转伸缩证明分数 Laplace 算子的对称积分式。

</div>
<div data-mb-exercise="ch110-ex02">

**习题 110.2（主值积分及最大值性质）。** 推导主值式，说明为何 $s<1/2$ 可绝对积分，而梯度非零且 $s\ge1/2$ 时一般不行。证明非局部最大值性质。

</div>
<div data-mb-exercise="ch110-ex03">

**习题 110.3（能量内积与缩放关系）。** 证明能量内积公式及缩放关系，核对系数 $1/C_{d,s}$ 与主值系数的差别。

</div>
<div data-mb-exercise="ch110-ex04">

**习题 110.4（热半群表示与核常数）。** 通过 Gamma 分部积分证明热半群表示，并直接将时间积分中的高斯热核还原为对称奇异积分常数。

</div>
<div data-mb-exercise="ch110-ex05">

**习题 110.5（算子端点极限）。** 对 Schwartz 函数证明 $s\downarrow0$、$s\uparrow1$ 时两个 $L^2$ 算子极限，并在 $d=1,s=1/2$ 时求主值系数。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十章)

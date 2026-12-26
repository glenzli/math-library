# 第一章　低频怎样调制高频，共振怎样落回常数

在圆周上，$\cos(Nx)$ 和 $\cos(Nx)$ 都只有频率 $\pm N$。它们相乘得到 $\tfrac12+\tfrac12\cos(2Nx)$，其中一半结果落在零频。如果其中一个波的频率很低，另一个很高，情况就不同，两者的乘积主要在高频附近。要让分布的乘法在取极限时有意义，需要先分清这两类频率相遇：可以逐带处理的低高项，以及高频抵消后可能不断积入低频的共振项。

## 1.1　用频带衡量分布

设 $\mathbb T=\mathbb R/(2\pi\mathbb Z)$，$e_k(x)=\exp(\mathrm i kx)$（$k\in\mathbb Z$）。Fourier 系数按归一化测度 $\mathrm dx/(2\pi)$ 计算。对复系数序列 $f_k$，记 $\langle k\rangle=1+|k|$，并令

$$
B_j=\{k\in\mathbb Z:2^j\le\langle k\rangle<2^{j+1}\},\qquad
b_j(f)=\sum_{k\in B_j}|f_k|,\qquad j=0,1,\ldots .
$$

各频带有限，$B_0=\{0\}$。对 $\gamma\in\mathbb R$，用 $\mathcal A^\gamma$ 表示满足

$$
\|f\|_\gamma=\sup_{j\ge0}2^{\gamma j}b_j(f)<\infty
$$

的序列空间。这里用的是每个频带内 Fourier 系数的绝对和。较大的 $\gamma$ 给出更小的空间，且对 $\gamma'\le\gamma$，有 $\|f\|_{\gamma'}\le\|f\|_\gamma$。

每个这样的序列都给出一个分布，定义 $\langle f,\varphi\rangle=\sum_k f_k\widehat{\varphi}(-k)$，其中 $\varphi$ 为光滑周期测试函数，配对对 $\varphi$ 线性。确实，对 $k\in B_j$，$|f_k|\le2^{-\gamma j}\|f\|_\gamma\le 2^{|\gamma|}\langle k\rangle^{-\gamma}\|f\|_\gamma$。对非零 $k$，反复分部积分给出 $|\widehat\varphi(k)|\le |k|^{-r}\|\varphi^{(r)}\|_\infty$，取整数 $r>\max(1,1-\gamma)$ 即有绝对收敛与有限阶测试范数界。这也说明 $\mathcal A^\gamma$ 内的范数收敛蕴含分布收敛。取测试 $e_{-k}$ 可以逐一读出各个系数。若系数满足 $f_{-k}=\overline{f_k}$，对应的是实分布。

当 $\gamma>0$ 时，$\sum_j b_j(f)\le(1-2^{-\gamma})^{-1}\|f\|_\gamma$。Fourier 级数绝对一致收敛，从而给出连续函数。反过来，负的 $\gamma$ 容许高频系数增长。在比较两份负正则输入的乘积时，逐个固定频率的变化未必由输入的范数控制。

## 1.2　把每对频率分给三部分

取如下 Lipschitz 截断函数 $\chi\colon[0,\infty)\to[0,1]$：

$$
\chi(t)=
\begin{cases}
1,&0\le t\le1/4,\\
2-4t,&1/4<t<1/2,\\
0,&t\ge1/2 .
\end{cases}
$$

定义共振权重

$$
r(k,\ell)=1-\chi\!\left(\frac{\langle k\rangle}{\langle\ell\rangle}\right)
-\chi\!\left(\frac{\langle\ell\rangle}{\langle k\rangle}\right).
$$

两个低高权重最多有一个非零，所以 $0\le r\le1$。若 $r(k,\ell)\ne0$，则 $\langle k\rangle$ 与 $\langle\ell\rangle$ 的比值严格介于 $1/4$ 和 $4$ 之间。对三角多项式 $f,g$，把普通乘积按输入频率对拆开：

$$
\begin{aligned}
f\prec g
&=\sum_{k,\ell} \chi\!\left(\frac{\langle k\rangle}{\langle\ell\rangle}\right) f_k g_\ell e_{k+\ell},\\
f\circ g
&=\sum_{k,\ell}r(k,\ell)f_k g_\ell e_{k+\ell},\\
fg&=f\prec g+g\prec f+f\circ g .
\end{aligned}
$$

这是在频率对上实现的 Bony 型分解。$f\prec g$ 是低频 $f$ 调制高频 $g$ 的副乘积，$f\circ g$ 记录相近输入频率的共振。等式逐对成立，因为三个权重相加等于 $1$。对一般序列，上式中的每项先视为候选定义，要由收敛估计保证。

低高部分中，$\chi\ne0$ 意味着 $\langle k\rangle<\langle\ell\rangle/2$，从而

$$
\tfrac12\langle\ell\rangle\le\langle k+\ell\rangle\le\tfrac32\langle\ell\rangle.
$$

这是由 $|\ell|-|k|\le|k+\ell|\le|\ell|+|k|$ 得到的。因此输出还在高频输入所在的若干相邻频带。共振部分只有上界 $\langle k+\ell\rangle\le5\langle\ell\rangle$。两个输入可以相互抵消，例如 $e_N\circ e_{-N}=1$，任意大的输入频率都能给零频贡献。

## 1.3　从频率几何得到乘积估计

**命题 1.1（低高项与共振估计）。** 取 $\alpha,\beta\in\mathbb R$、$f\in\mathcal A^\alpha$、$g\in\mathcal A^\beta$。

- 若 $\alpha>0$，则 $\|f\prec g\|_\beta\le C_{\alpha,\beta}\|f\|_\alpha\|g\|_\beta$。
- 若 $\alpha<0$，则 $\|f\prec g\|_{\alpha+\beta}\le C_{\alpha,\beta}\|f\|_\alpha\|g\|_\beta$。
- 若 $\alpha+\beta>0$，则 $\|f\circ g\|_{\alpha+\beta}\le C_{\alpha,\beta}\|f\|_\alpha\|g\|_\beta$。

处于这些范围时，所写的 Fourier 公式定义相应的分布，并给出连续双线性映射。

**证明。** 先看低高。固定输出频率 $m=k+\ell$ 时，$\langle\ell\rangle\le 2\langle m\rangle$，所以只有有限个输入对。若 $\ell\in B_j$ 且输出在 $B_i$，低高几何使 $|i-j|\le2$，且任何有贡献的 $k$ 都在编号不大于 $j+1$ 的频带。于是

$$
b_i(f\prec g)\le
\sum_{\substack{j\ge0\\|j-i|\le2}} b_j(g)
\left(\sum_{h=0}^{j+1} b_h(f)\right).
$$

此式右侧按 $j$ 将高频带质量与该尺度以下的低频总质量相乘。若 $\alpha>0$，低频和至多 $(1-2^{-\alpha})^{-1}\|f\|_\alpha$。若 $\alpha<0$，有限几何和至多 $C_\alpha\,2^{-\alpha j}\|f\|_\alpha$。再代入 $b_j(g)\le2^{-\beta j}\|g\|_\beta$ 并对有限个相邻 $j$ 求和，就分别得到两条低高估计。

对共振，若 $\ell\in B_j$，则有贡献的 $k$ 只在编号距 $j$ 不超过 $3$ 的带中。所有这些频率对的系数绝对和，因此至多为

$$
b_j(g)\sum_{\substack{h\ge0\\|h-j|\le3}}b_h(f)
\le C_\alpha 2^{-(\alpha+\beta)j}\|f\|_\alpha\|g\|_\beta .
$$

当 $\alpha+\beta>0$，右侧对 $j$ 可和，故共振的候选系数绝对收敛。又由 $\langle k+\ell\rangle\le5\langle\ell\rangle$，若输出在 $B_i$，必有 $j\ge i-4$。仅对 $j\ge\max(0,i-4)$ 求和，得到 $b_i(f\circ g)\le C_{\alpha,\beta}2^{-(\alpha+\beta)i}\|f\|_\alpha\|g\|_\beta$。各界都只用固定指数与截断常数。乘积的双线性由系数公式得到，在估计的左侧对两个输入分别作差，就得到连续性。

重要的差别在求和的方向。低高项只对输出附近的有限个输入频带求和。共振项要对输出频率以上的所有可用输入带求和。正的正则和让这条尾部级数收敛。

## 1.4　负的正则和为什么需要附加数据

取 $\alpha>0$、$\beta<0$，写 $s=\alpha+\beta<0$，并选 $0<\varepsilon<-s$。对整数 $N\to\infty$，令

$$
f_N=N^{-\alpha-\varepsilon}\cos(Nx),\qquad
g_N=2N^{\alpha+\varepsilon}\cos(Nx).
$$

这里 $\pm N$ 在同一带，且若 $N\in B_j$，则 $2^j\le1+N<2^{j+1}$，所以 $2^{\gamma j}$ 与 $N^\gamma$ 相差至多只依赖 $\gamma$ 的常数。于是 $\|f_N\|_\alpha\le C_\alpha N^{-\varepsilon}\to0$，$\|g_N\|_\beta\le C_\beta N^{s+\varepsilon}\to0$。但这两波的所有输入频率对权重都是 $r=1$，从而

$$
f_N\circ g_N=f_N g_N=1+\cos(2Nx).
$$

右边在 $\mathcal A^s$ 中趋向 $1$，因为 $s<0$，振荡项的范数至多为 $C_s N^s$。取测试函数 $1$ 也立刻读到恒定的零频系数。

因此不存在从 $\mathcal A^\alpha\times\mathcal A^\beta$ 到分布的连续映射，在所有三角多项式上都等于共振乘积。这样的映射在 $(0,0)$ 上必须给出 $0$，而这列逼近给出 $1$。将 $g_N$ 的振幅乘任意实数，偏差还可取其他常数。若某个问题能先指定参考波与分布的共振极限，这部分信息可以加入输入。[第二章](02_enhanced_resonance_and_controlled_products.md)讨论怎样把它传给一个受控表达。

## 习题

<div data-mb-exercise="para-01-01">

**1.1　逐带截断的连续函数。** 若 $f\in\mathcal A^\alpha$、$\alpha>0$，证明删去 $B_0,\ldots,B_J$ 之后的 Fourier 级数在上确界范数中的大小至多为 $(1-2^{-\alpha})^{-1}2^{-\alpha(J+1)}\|f\|_\alpha$。再给出在 $\mathcal A^0$ 中一列逐带部分和在某一点发散的例子。

</div>

<div data-mb-exercise="para-01-02">

**1.2　逐对计算三个权重。** 对 $(f,g)=(e_1,e_7)$、$(e_1,e_5)$ 和 $(e_N,e_{-N})$（$N\ge1$），分别算出 $f\prec g$、$g\prec f$ 和 $f\circ g$。

</div>

<div data-mb-exercise="para-01-03">

**1.3　低正则系数消耗的指数。** 固定 $\alpha<0$、$\beta\in\mathbb R$ 与 $\delta>0$。取 $f_N=(1+N)^{-\alpha}e_N$、$g_N=(1+8N)^{-\beta}e_{8N}$。验证输入范数一致有界，并证明 $f_N\prec g_N$ 的 $\mathcal A^{\alpha+\beta+\delta}$ 范数无界。

</div>

<div data-mb-exercise="para-01-04">

**1.4　两个正正则输入。** 设 $\alpha,\beta>0$，$f\in\mathcal A^\alpha$、$g\in\mathcal A^\beta$。证明通常函数乘积 $fg$ 属于 $\mathcal A^{\min(\alpha,\beta)}$，并给出范数界。说明为什么按频率对拆分的三个和确实相加为原乘积。

</div>

<div data-mb-exercise="para-01-05">

**1.5　正则和等于零。** 固定 $\alpha>0$，记 $N_j=8^j$，并取
$$
f_n=n^{-1/2}\sum_{j=1}^n N_j^{-\alpha}\cos(N_jx),
\qquad
g_n=n^{-1/2}\sum_{j=1}^n N_j^\alpha\cos(N_jx).
$$
证明 $\|f_n\|_\alpha+\|g_n\|_{-\alpha}\to0$，而 $f_n\circ g_n$ 在 $\mathcal A^0$ 中趋向非零常数。说明相隔八倍的频率为什么不会互相进入共振项。

</div>

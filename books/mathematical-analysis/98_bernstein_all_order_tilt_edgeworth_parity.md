# 第九十八章 Bernstein 强倾斜的任意阶 Edgeworth 展开与奇偶消失

第97章证明一般内部指数正则变化 Bernstein 倾斜密度具有带定量余项的二阶 Edgeworth 展开。本章建立任意固定阶的累积量展开方法，用一个加权整数指标记录每个复指数项的数量级；全频 Fourier 主控使这些有限展开可严格传递到密度及其导数。更重要的是，在鞍点均值处，奇数级修正精确消失，因此可将鞍点密度的余项进一步加强，而不是仅把低阶误差形式化地写到高阶。

## 98.1 精确累积量的分级

保留第96至97章的假设：$X\ge0$，$\mathbb E e^{-tX}=e^{-\psi(t)}$，$\psi(0+)=0$，$\psi$ 是无穷端指数 $\alpha\in(0,1)$ 的正则变化 Bernstein 函数。令

$$
m_t=\psi'(t),\quad \sigma_t^2=-\psi''(t),\quad H=t\sigma_t,\quad
M_j(t)=\int s^j e^{-ts}d\nu(s).
$$

由第96章，$H\to\infty$，$M_2=\sigma_t^2$，倾斜标准变量 $Y_t=(X-m_t)/\sigma_t$ 的连续特征指数由 Levy 积分给出。定义对 $j\ge3$ 的真实标准化累积量系数

$$
c_j(t)=\frac{M_j(t)}{j!\,\sigma_t^j}.
$$

由于 $M_j(t)\sim\alpha(1-\alpha)\cdots(j-1-\alpha)\psi(t)/t^j$ 且 $H^2\asymp\psi(t)$，得到

$$
c_j(t)=O(H^{-(j-2)}),\qquad
H^{j-2}c_j(t)\longrightarrow
\frac{\prod_{v=2}^{j-1}(v-\alpha)}{j!}.
$$

第97章的 $a_t,b_t$ 分别为 $c_3,c_4$。这里给每个 $c_j$ 赋预测阶数 $j-2$；真实系数仍保留其 $t$ 依赖，不用极限值代替。

对于任意固定正整数 $N$，对特征指数展开至 $N+2$ 次，得到

$$
\log\chi_t(u)=-u^2/2+\sum_{j=3}^{N+2}c_j(t)(iu)^j+R_{t,N}(u),
\qquad |R_{t,N}(u)|\le C_N H^{-N-1}|u|^{N+3}.
$$

证明是将实相位 $us/\sigma_t$ 代入指数函数的 Taylor 余项，绝对值不超过 $|us/\sigma_t|^{N+3}/(N+3)!$，乘 $e^{-ts}$ 后积分。此上界由 $M_{N+3}/\sigma_t^{N+3}=O(H^{-N-1})$ 给出。

## 98.2 任意固定阶的有限多指标多项式

令 $\boldsymbol m=(m_3,\ldots,m_{N+2})$ 为非负整数多指标，定义其阶数、Hermite 次数和系数

$$
w(\boldsymbol m)=\sum_{j=3}^{N+2}(j-2)m_j,\qquad
d(\boldsymbol m)=\sum_{j=3}^{N+2}jm_j,\qquad
C_{\boldsymbol m}(t)=\prod_{j=3}^{N+2}\frac{c_j(t)^{m_j}}{m_j!}.
$$

于是 $C_{\boldsymbol m}=O(H^{-w(\boldsymbol m)})$，且 $d(\boldsymbol m)\equiv w(\boldsymbol m)\pmod 2$（两者相差 $2\sum_jm_j$）。考虑近似特征函数

$$
\chi_{t,N}^{\rm app}(u)=e^{-u^2/2}
\sum_{w(\boldsymbol m)\le N} C_{\boldsymbol m}(t)(iu)^{d(\boldsymbol m)} .
$$

求和范围有限，因为每个非零指标的权至少一。空指标对应常数项1。

**引理（任意阶带权 Fourier 余项）。** 对任意固定整数 $N\ge1,k\ge0$，

$$
\int_{\mathbb R}(1+|u|^k)|\chi_t(u)-\chi_{t,N}^{\rm app}(u)|du
=O_{N,k}(H^{-N-1}).
$$

**证明。** 在低频区间 $|u|\le H^{1/10}$，设 $A_t(u)=\sum_{j=3}^{N+2}c_j(t)(iu)^j$。对 $j\ge3$，$|c_ju^j|\le C H^{-(j-2)+j/10}\to0$ 一致成立；$|R_{t,N}(u)|\le C H^{-N-1+(N+3)/10}\to0$，故两者在该区间都一致小于一（足够大 $t$）。指数函数在有界复圆盘上 Lipschitz，可以先删去 $R_{t,N}$，代价 $O(H^{-N-1}|u|^{N+3})$。再将 $e^{A_t}$ 展开至普通幂次数 $N$：

$$
e^{A_t}=\sum_{v=0}^N \frac{A_t^v}{v!}+O_N(|A_t|^{N+1}).
$$

因为 $A_t=O(H^{-1}(1+|u|^{N+2}))$，指数余项可界于 $H^{-N-1}$ 乘固定多项式。在有限和中按多项式乘积展开，单项式对应某个多指标，系数恰为 $C_{\boldsymbol m}(iu)^{d(\boldsymbol m)}$；每个被删除的项满足 $w(\boldsymbol m)\ge N+1$，同样受 $H^{-N-1}$ 乘固定多项式控制。所有满足 $w\le N$ 的指标总次数 $\sum m_j\le w\le N$，因此没有漏掉应保留的项。将这些界乘回 $e^{-u^2/2}$，便得到低频区间的可积控制。

对余下的高频区间，第96.2节给 $|\chi_t(u)|\le e^{-c\min(u^2,|u|^{\alpha/2})}$，乘任意固定权 $1+|u|^k$，其 $|u|>H^{1/10}$ 尾积分仍比 $H$ 的任意负幂更小。近似特征函数为固定次数多项式乘 Gaussian，其系数一致有界，也具有同样的超多项式尾衰减。合并两段即得所需结论。

## 98.3 密度及导数的全阶有限展开

用 $\varphi(y)=e^{-y^2/2}/\sqrt{2\pi}$，概率论 Hermite 多项式记为 $\mathcal H_m(y)=(-1)^m\varphi^{(m)}(y)/\varphi(y)$。因为 $(iu)^m e^{-u^2/2}$ 的逆 Fourier 变换为 $\mathcal H_m(y)\varphi(y)$，前节引理直接给出

$$
\boxed{
p_t(y)=\varphi(y)\sum_{w(\boldsymbol m)\le N}C_{\boldsymbol m}(t)
\mathcal H_{d(\boldsymbol m)}(y)+O_N(H^{-N-1}).
}
$$

余项在整个实轴一致。对任意固定阶 $k$ 微分后，余项仍在整个实轴上为 $O_{N,k}(H^{-N-1})$，因为 Fourier 逆变换的 $k$ 次导数对应乘 $(-iu)^k$，由同一个带权估计控制。

该定理对每个固定 $N$ 有效，常数可依赖 $N$、光滑阶数和 $\psi$。它没有声称当 $N\to\infty$ 时级数必收敛，也没有给出最优截断阶数。这种有限阶渐近与形式上的无穷 Edgeworth 级数必须区分。

为使分级具体化，列出权重2、3、4的多指标项：

$$
\begin{aligned}
E_2(y)&=c_4\mathcal H_4(y)+\tfrac12c_3^2\mathcal H_6(y),\\
E_3(y)&=c_5\mathcal H_5(y)+c_3c_4\mathcal H_7(y)+\tfrac16 c_3^3\mathcal H_9(y),\\
E_4(y)&=c_6\mathcal H_6(y)+(c_3c_5+\tfrac12c_4^2)\mathcal H_8(y)
+\tfrac12c_3^2c_4\mathcal H_{10}(y)+\tfrac1{24}c_3^4\mathcal H_{12}(y).
\end{aligned}
$$

例如 $E_4$ 的四组系数对应整数4按允许权重1、2、3、4的全部分拆。

## 98.4 鞍点均值处的奇偶消失

Hermite 多项式在零点具有精确值

$$
\mathcal H_{2m+1}(0)=0,\qquad
\mathcal H_{2m}(0)=(-1)^m\frac{(2m)!}{2^m m!}.
$$

这由 Gaussian Taylor 展开或 Hermite 生成函数直接得到。由于 $d(\boldsymbol m)\equiv w(\boldsymbol m)\pmod2$，均值处 $y=0$ 所有奇权重项消失。给定整数 $K\ge0$，取上一节展开阶数 $N=2K+1$，则

$$
\frac{p_t(0)}{\varphi(0)}
=\sum_{\substack{w(\boldsymbol m)\le2K\\w(\boldsymbol m)\ {\rm even}}}
C_{\boldsymbol m}(t)\mathcal H_{d(\boldsymbol m)}(0)
+O_K(H^{-2K-2}).
$$

因此不仅得到每个固定偶阶修正，还能通过多保留一个本来消失的奇阶，保证余项至少低两级。比如定义 $A_2=3c_4-15c_3^2/2$，以及

$$
A_4=-15c_6+105(c_3c_5+c_4^2/2)
-\frac{945}{2}c_3^2c_4+\frac{10395}{24}c_3^4.
$$

由取 $K=2$ 可得 $p_t(0)=\varphi(0)(1+A_2+A_4+O(H^{-6}))$。对真实鞍点 $m_t=x$、$I(x)=\psi(t)-tx$，还原密度给

$$
\boxed{
f(x)=\frac{e^{-I(x)}}{\sqrt{2\pi}\sigma_t}\left(1+A_2(t)+A_4(t)+O(H^{-6})\right).
}
$$

与第97章二阶结果相比，即使不保留 $A_4$，在均值处也可获得余项 $O(H^{-4})$，而不是通用全轴展开的 $O(H^{-3})$。这是精确的奇偶抵消，不是事先假定密度在均值处恰好对称。

## 习题

<div data-mb-exercise="ch98-ex01">

利用 $M_j$ 与 $M_2$ 的正则变化首项，计算 $c_jH^{j-2}$ 的极限，对 $j=3,4,5$ 特别写出显式常数。

</div>
<div data-mb-exercise="ch98-ex02">

核对有限多指标展开中的阶数 $w$、次数 $d$ 及组合系数。列出权重3和4的全部多指标项，说明没有遗漏。

</div>
<div data-mb-exercise="ch98-ex03">

详细证明第98.2节高频积分比 $H^{-N-1}$ 更小，并解释为什么任意固定 $k$ 阶导数仍得到相同的余项数量级。

</div>
<div data-mb-exercise="ch98-ex04">

从 Gaussian Taylor 展开推导 $\mathcal H_{2m}(0)$ 及奇阶零值，核对正文 $A_4$ 中的四个数值系数。

</div>
<div data-mb-exercise="ch98-ex05">

对半稳定指数 $\psi(t)=\sqrt t$，利用其精确密度与 $c_j$ 的显式缩放，证明鞍点处所有严格正偶权重的总修正项均恒为零。

</div>

[本章习题解答](SOLUTIONS.md#第九十八章)

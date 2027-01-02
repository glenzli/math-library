# 第九十八章　Bernstein 倾斜分布的任意阶 Edgeworth 展开及奇偶消失

第97章建立了一般正则变化 Bernstein 指数倾斜密度的二阶 Edgeworth 型展开。本章以多指标的加权阶数组织实际累积量，在任意固定截断阶获得带权 Fourier 积分估计和密度展开。利用 Hermite 多项式的奇偶性，进一步证明鞍点处奇权重项严格相消，从而提高密度渐近式的余项阶数。

## 98.1　实际累积量的渐近分级

沿用第96、97章的假设：$X$ 为非负有限随机变量，$\mathbb E e^{-tX}=e^{-\psi(t)}$，$\psi(0+)=0$，$\psi$ 是无穷端指数 $\alpha\in(0,1)$ 的正则变化 Bernstein 函数。令

$$
m_t=\psi'(t),\quad \sigma_t^2=-\psi''(t),\quad H=t\sigma_t,\quad
M_j(t)=\int s^j e^{-ts}d\nu(s).
$$

由第96章，$H\to\infty$，$M_2=\sigma_t^2$，倾斜标准化变量 $Y_t=(X-m_t)/\sigma_t$ 的连续特征指数由 Lévy 积分得到。对于整数 $j\ge3$，定义实际标准化累积量（除以 $j!$ 的系数）

$$
c_j(t)=\frac{M_j(t)}{j!\,\sigma_t^j}.
$$

由 $c_jH^{j-2}=t^{j-2}M_j/(j!M_2)$、$M_j(t)\sim\alpha(1-\alpha)\cdots(j-1-\alpha)\psi(t)/t^j$ 和 $H^2\asymp\psi(t)$，得到

$$
c_j(t)=O(H^{-(j-2)}),\qquad
H^{j-2}c_j(t)\longrightarrow
\frac{\prod_{v=2}^{j-1}(v-\alpha)}{j!}.
$$

第97章的 $a_t,b_t$ 分别为 $c_3,c_4$。这里给每个 $c_j$ 赋予渐近权重 $j-2$；保留系数对 $t$ 的依赖关系，不以极限值代替。

对于任意固定正整数 $N$，将特征指数 Taylor 展开至 $N+2$ 次，得到

$$
\log\chi_t(u)=-u^2/2+\sum_{j=3}^{N+2}c_j(t)(iu)^j+R_{t,N}(u),
\qquad |R_{t,N}(u)|\le C_N H^{-N-1}|u|^{N+3}.
$$

这是将实相位 $us/\sigma_t$ 代入指数函数的 Taylor 余项，绝对值不超过 $|us/\sigma_t|^{N+3}/(N+3)!$，乘 $e^{-ts}$ 后积分。由 $M_{N+3}/\sigma_t^{N+3}=O(H^{-N-1})$ 得到。

## 98.2　有限多指标展开及带权 Fourier 余项

令 $\boldsymbol m=(m_3,\ldots,m_{N+2})$ 为非负整数多指标，定义其权重、Hermite 多项式次数及系数

$$
w(\boldsymbol m)=\sum_{j=3}^{N+2}(j-2)m_j,\qquad
d(\boldsymbol m)=\sum_{j=3}^{N+2}jm_j,\qquad
C_{\boldsymbol m}(t)=\prod_{j=3}^{N+2}\frac{c_j(t)^{m_j}}{m_j!}.
$$

于是 $C_{\boldsymbol m}=O(H^{-w(\boldsymbol m)})$，且 $d(\boldsymbol m)\equiv w(\boldsymbol m)\pmod 2$（两者相差 $2\sum_jm_j$）。定义 Fourier 近似函数（不要求其为概率特征函数）

$$
\chi_{t,N}^{\rm app}(u)=e^{-u^2/2}
\sum_{w(\boldsymbol m)\le N} C_{\boldsymbol m}(t)(iu)^{d(\boldsymbol m)} .
$$

求和范围有限，因为对任意 $j\ge3$ 有 $(j-2)m_j\ge m_j$，从而 $w\le N$ 蕴含 $\sum_jm_j\le N$。零多指标对应常数项1。

**引理（任意阶带权 Fourier 余项）。** 对任意固定整数 $N\ge1,k\ge0$，

$$
\int_{\mathbb R}(1+|u|^k)|\chi_t(u)-\chi_{t,N}^{\rm app}(u)|du
=O_{N,k}(H^{-N-1}).
$$

**证明。** 在低频区间 $|u|\le H^{1/10}$，设 $A_t(u)=\sum_{j=3}^{N+2}c_j(t)(iu)^j$。对 $j\ge3$，$|c_ju^j|\le C H^{-(j-2)+j/10}\to0$ 一致成立；$|R_{t,N}(u)|\le C H^{-N-1+(N+3)/10}\to0$，故两者在该区间对充分大的 $t$ 一致小于一。指数函数在有界复圆盘上满足 Lipschitz 估计（$e^{A+R}-e^A=R\int_0^1e^{A+\theta R}d\theta$）。因而去掉 $R_{t,N}$ 引入的误差为 $O(H^{-N-1}|u|^{N+3})$。再将 $e^{A_t}$ 的普通 Taylor 展开截断于 $N$：

$$
e^{A_t}=\sum_{v=0}^N \frac{A_t^v}{v!}+O_N(|A_t|^{N+1}).
$$

因为 $A_t=O(H^{-1}(1+|u|^{N+2}))$，指数余项可由 $H^{-N-1}$ 乘固定多项式。对有限和使用多项式展开，单项式对应某个多指标，系数恰为 $C_{\boldsymbol m}(iu)^{d(\boldsymbol m)}$；每个被删除的项满足 $w(\boldsymbol m)\ge N+1$，同样由 $H^{-N-1}$ 乘固定多项式控制。所有满足 $w\le N$ 的指标总次数 $\sum m_j\le w\le N$，故所有应保留项均在截断和式中。将这些界乘回 $e^{-u^2/2}$，便得到低频区间的可积误差界。

对其余高频区间，第96.2节给出 $|\chi_t(u)|\le e^{-c\min(u^2,|u|^{\alpha/2})}$，乘任意固定权 $1+|u|^k$，其 $|u|>H^{1/10}$ 尾积分相对于 $H$ 的任意固定负幂均为小量。Fourier 近似函数为固定次数多项式乘以高斯密度，其系数一致有界，也具有同样的快于任意固定负幂的尾衰减。合并两个频率区域的估计即得结论。

## 98.3　密度及导数的任意固定阶展开

用 $\varphi(y)=e^{-y^2/2}/\sqrt{2\pi}$，概率型 Hermite 多项式记为 $\mathcal H_m(y)=(-1)^m\varphi^{(m)}(y)/\varphi(y)$。因为 $(iu)^m e^{-u^2/2}$ 的逆 Fourier 变换为 $\mathcal H_m(y)\varphi(y)$，由前节引理得到

$$
\boxed{
p_t(y)=\varphi(y)\sum_{w(\boldsymbol m)\le N}C_{\boldsymbol m}(t)
\mathcal H_{d(\boldsymbol m)}(y)+O_N(H^{-N-1}).
}
$$

余项在整个实轴一致。对任意固定阶 $k$ 微分后，余项仍在整个实轴上为 $O_{N,k}(H^{-N-1})$，因为 Fourier 逆变换的 $k$ 次导数对应乘 $(-iu)^k$，由同一个带权估计控制。

该定理对每个固定 $N$ 有效，常数可依赖 $N$、光滑阶数和 $\psi$。它不意味着当 $N\to\infty$ 时相应无穷级数必然收敛，也没有给出最优截断阶数。任意固定阶的渐近展开与无穷级数的收敛性是不同的结论。

例如，取 $N\ge4$，列出权重2、3、4的多指标项：

$$
\begin{aligned}
E_2(y)&=c_4\mathcal H_4(y)+\tfrac12c_3^2\mathcal H_6(y),\\
E_3(y)&=c_5\mathcal H_5(y)+c_3c_4\mathcal H_7(y)+\tfrac16 c_3^3\mathcal H_9(y),\\
E_4(y)&=c_6\mathcal H_6(y)+(c_3c_5+\tfrac12c_4^2)\mathcal H_8(y)
+\tfrac12c_3^2c_4\mathcal H_{10}(y)+\tfrac1{24}c_3^4\mathcal H_{12}(y).
\end{aligned}
$$

例如 $E_4$ 的四组系数由整数4在允许权重1、2、3、4下的五种分拆给出。

## 98.4　鞍点密度的奇偶抵消

Hermite 多项式在零点具有精确值

$$
\mathcal H_{2m+1}(0)=0,\qquad
\mathcal H_{2m}(0)=(-1)^m\frac{(2m)!}{2^m m!}.
$$

这由高斯密度的 Taylor 展开或 Hermite 生成函数直接得到。由于 $d(\boldsymbol m)\equiv w(\boldsymbol m)\pmod2$，均值处 $y=0$ 所有奇权重项消失。给定非负整数 $K$，取上一节展开阶数 $N=2K+1$，则

$$
\frac{p_t(0)}{\varphi(0)}
=\sum_{\substack{w(\boldsymbol m)\le2K\\w(\boldsymbol m)\ {\rm even}}}
C_{\boldsymbol m}(t)\mathcal H_{d(\boldsymbol m)}(0)
+O_K(H^{-2K-2}).
$$

因此不仅得到每个固定偶阶修正，还能通过将截断阶提高至下一奇数阶，利用该阶的消失，将余项降低至下一偶阶。比如定义 $A_2=3c_4-15c_3^2/2$，以及

$$
A_4=-15c_6+105(c_3c_5+c_4^2/2)
-\frac{945}{2}c_3^2c_4+\frac{10395}{24}c_3^4.
$$

取 $K=2$ 即得 $p_t(0)=\varphi(0)(1+A_2+A_4+O(H^{-6}))$。对真实鞍点 $m_t=x$、$I(x)=\psi(t)-tx$，由密度测度变换公式得到

$$
\boxed{
f(x)=\frac{e^{-I(x)}}{\sqrt{2\pi}\sigma_t}\left(1+A_2(t)+A_4(t)+O(H^{-6})\right).
}
$$

与第97章二阶结果相比，即使不保留 $A_4$，在均值处也可获得余项 $O(H^{-4})$，而不是通用全轴展开的 $O(H^{-3})$。该结论来自 Hermite 多项式的精确奇偶性，不要求倾斜密度关于均值对称。

## 98.5　习题

<div data-mb-exercise="ch98-ex01">

**习题 98.1（标准化累积量的极限系数）。** 利用 $M_j$ 与 $M_2$ 的正则变化首项，计算 $c_jH^{j-2}$ 的极限，对 $j=3,4,5$ 特别写出显式常数。

</div>
<div data-mb-exercise="ch98-ex02">

**习题 98.2（多指标阶数和组合系数）。** 核对有限多指标展开中的阶数 $w$、次数 $d$ 及组合系数。列出权重3和4的全部多指标项，说明没有遗漏。

</div>
<div data-mb-exercise="ch98-ex03">

**习题 98.3（高频积分及导数的余项）。** 详细证明第98.2节高频积分比 $H^{-N-1}$ 更小，并解释为什么任意固定 $k$ 阶导数仍得到相同的余项数量级。

</div>
<div data-mb-exercise="ch98-ex04">

**习题 98.4（Hermite 零点值与四阶系数）。** 从 高斯密度的 Taylor 展开推导 $\mathcal H_{2m}(0)$ 及奇阶零值，核对正文 $A_4$ 中的四个数值系数。

</div>
<div data-mb-exercise="ch98-ex05">

**习题 98.5（指数二分之一的全阶奇偶抵消）。** 对半稳定指数 $\psi(t)=\sqrt t$，利用其精确密度与 $c_j$ 的显式缩放，证明鞍点处所有严格正偶权重的总修正项均恒为零。

</div>

[本章习题解答](SOLUTIONS.md#第九十八章)

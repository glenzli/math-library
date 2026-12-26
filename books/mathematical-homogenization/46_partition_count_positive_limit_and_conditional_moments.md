# 第四十六章　可交换划分的归一化块数极限为何几乎必然严格为正

第四十五章从二参数可交换划分的预测规则出发，证明了块数 $K_n$ 经 $n^\alpha$ 归一化收敛到一个非负、非退化的随机量 $S$，并计算其一、二阶矩。但非负且非退化不能推出 $S>0$ 几乎必然。本章补足这一点：利用全部条件上升阶乘矩、块数最终不断增长及一个相对条件方差上界，排除极限在零点的质量。随后计算所有阶矩，并证明它们唯一决定极限分布。

## 46.1　上升阶乘的条件递推

继续使用前章的参数 $0<\alpha<1$、$\theta>-\alpha$，以及历史 $\mathcal F_n$。令
$$
 C_n=K_n+\theta/\alpha,\quad c=1+\theta/\alpha>0 .
$$
预测规则 (45.3) 意味 $C_{n+1}=C_n+1$ 的条件概率为 $\alpha C_n/(n+\theta)$，其余情况下保持原值。在 $n=1$ 时 $C_1=c$。记 $u^{\overline j}=u(u+1)\cdots(u+j-1)$ 为 $j$ 阶上升阶乘，$j$ 为正整数。

**引理 46.1（条件上升阶乘矩）。** 对任意整数 $m\ge n\ge1$、$j\ge1$，
$$
 \mathbb E[C_m^{\overline j}\mid\mathcal F_n]
  =C_n^{\overline j}
    \frac{\Gamma(m+\theta+j\alpha)\Gamma(n+\theta)}
         {\Gamma(m+\theta)\Gamma(n+\theta+j\alpha)} .
 \tag{46.1}
$$

**证明。** 对正数 $u$，上升阶乘满足
$(u+1)^{\overline j}-u^{\overline j}=(j/u)u^{\overline j}$，这是消去共同因子后立即得到的恒等式。将它与增一条件概率相乘，
$$
 \mathbb E[C_{n+1}^{\overline j}\mid\mathcal F_n]
 =\left(1+\frac{j\alpha}{n+\theta}\right)C_n^{\overline j}.
$$
逐步用塔式性质迭代至 $m$，并将 $\prod_{t=n}^{m-1}(1+j\alpha/(t+\theta))$ 写为 Gamma 函数比值得 (46.1)。注意所有 Gamma 参数正（因为 $n+\theta\ge1+\theta>0$）；每个有限时刻 $C_n$ 有界，条件矩均存在。证毕。

这同时推广了前章的一阶条件平均和二阶上升阶乘矩，而没有额外引入独立性假设。

## 46.2　全部阶矩与条件极限矩

沿用第四十五章已经证明的
$$
 n^{-\alpha}K_n\longrightarrow S
 \quad\text{几乎必然及在 }L^2\text{ 中}.
$$
同样结论对 $n^{-\alpha}C_n$ 成立，因为两者相差趋零的确定性项。

**定理 46.2（极限的所有整数矩）。** 对每个正整数 $j$，
$$
 \mathbb E S^j=c^{\overline j}
          \frac{\Gamma(1+\theta)}{\Gamma(1+\theta+j\alpha)} .
 \tag{46.2}
$$
固定任意 $n$，还有
$$
 \mathbb E[S^j\mid\mathcal F_n]
 =C_n^{\overline j}
       \frac{\Gamma(n+\theta)}{\Gamma(n+\theta+j\alpha)} .
 \tag{46.3}
$$

**证明。** 由于 $C_m>0$，有普通幂 $C_m^l\le C_m^{\overline l}$。用 (46.1) 在 $n=1$ 的无条件形式及 Gamma 比值渐近，得到每个固定 $l\ge1$ 都有
$\sup_m\mathbb E[(C_m/m^\alpha)^l]<\infty$。特别对给定 $j$，取 $l=j+1$，则 $(C_m/m^\alpha)^j$ 一致可积（因为具有统一有界的 $1+1/j$ 阶矩），并几乎必然趋于 $S^j$，从而在 $L^1$ 内收敛。另外
$C_m^{\overline j}-C_m^j$ 是次数至多 $j-1$ 的多项式，系数非负；各低阶矩有增长界 $O(m^{\alpha l})$，故
$$
 \mathbb E\left[\frac{C_m^{\overline j}-C_m^j}{m^{j\alpha}}\right]\longrightarrow0 .
$$
所以 $C_m^{\overline j}/m^{j\alpha}$ 也在 $L^1$ 中趋于 $S^j$。取条件期望时，$L^1$ 收敛保持（条件期望在 $L^1$ 中为压缩映射）。另一方面，把 (46.1) 除以 $m^{j\alpha}$ 并令 $m\to\infty$，Gamma 比值渐近给其右侧趋于 (46.3) 的表达式，因为 $C_n$ 对固定 $n$ 有界，这部分也在 $L^1$ 中收敛。由极限唯一性得 (46.3)，取 $n=1$ 得 (46.2)。证毕。

在 $j=1,2$ 时正好还原 (45.6)。条件矩的表达式则保留了当前块数对最终极限的影响，下一节用它的相对方差来排除零质量。

## 46.3　条件方差会随着当前块数增长而变小

首先，$K_n$ 几乎必然趋于无穷。因为它是非减整数序列，如果不趋于无穷就必须从某有限时刻 $n$ 起保持某个有限水平 $k$。给定 $K_n=k$，未来连续 $M-n$ 步都不新增块的条件概率恰为
$$
 \prod_{j=n}^{M-1}\left(1-\frac{\theta+\alpha k}{j+\theta}\right).
$$
这里分子常数 $\theta+\alpha k>0$，每个因子在 $[0,1]$ 内；使用 $\log(1-x)\le-x$（如某项为零则乘积直接为零）及调和尾和发散，令 $M\to\infty$ 得概率为零。对所有可能的 $n,k$ 取可数并，知永远停止增长事件概率为零。因此 $C_n\to\infty$ 几乎必然。

**定理 46.3（块数极限严格正）。** $S>0$ 几乎必然。

**证明。** 由 (46.3)，记
$$
 a_n=\mathbb E[S\mid\mathcal F_n]
   =C_n\frac{\Gamma(n+\theta)}{\Gamma(n+\theta+\alpha)}>0.
$$
再用条件二阶矩，得到
$$
 \frac{\mathbb E[S^2\mid\mathcal F_n]}{a_n^2}
 =\left(1+\frac1{C_n}\right)
       \frac{\Gamma(n+\theta+\alpha)^2}
            {\Gamma(n+\theta)\Gamma(n+\theta+2\alpha)}
 \le 1+\frac1{C_n}.
 \tag{46.4}
$$
最后不等式来自 Gamma 函数的对数凸性：对正参数 $u,v$，Gamma 积分的 Cauchy–Schwarz 不等式直接给 $\Gamma((u+v)/2)^2\le\Gamma(u)\Gamma(v)$，取 $u=n+\theta,v=n+\theta+2\alpha$ 即得。

因此条件方差至多 $a_n^2/C_n$。由条件 Chebyshev 不等式，
$$
 \Pr(S=0\mid\mathcal F_n)
 \le\Pr(|S-a_n|\ge a_n\mid\mathcal F_n)
 \le\frac1{C_n}.
$$
将右端进一步与一取最小值，再取期望，由 $C_n\to\infty$ 几乎必然及有界收敛，
$$
 \Pr(S=0)\le\mathbb E[\min(1,1/C_n)]\longrightarrow0 .
$$
结合前章已经证明 $S\ge0$，结论得证。证毕。

这一步的关键不是简单提高无条件矩的阶数，而是条件方差相对于条件均值平方的比值随 $C_n$ 增大趋零；因此极限在零点的可能性可以在任意晚的已有划分上被排除。

## 46.4　整数矩决定极限分布

令 $m_0=1,m_j=\mathbb ES^j$，由 (46.2)
$$
 \frac{m_{j+1}/(j+1)!}{m_j/j!}
 =\frac{c+j}{j+1}\,
 \frac{\Gamma(1+\theta+j\alpha)}
      {\Gamma(1+\theta+(j+1)\alpha)}
 \longrightarrow0.
$$
最后一项的量级为 $(j\alpha)^{-\alpha}$，而第一个因子趋一。因此任意固定 $t>0$，幂级数 $\sum_jm_jt^j/j!$ 收敛。由于 $S\ge0$，指数幂级数的非负部分和单调递增，Tonelli 或单调收敛定理给 $\mathbb E e^{tS}=\sum_jm_jt^j/j!<\infty$。对 $t<0$，利用正参数 $|t|$ 的可积性同样可逐项交换，故
$$
 \mathbb E e^{tS}=\sum_{j=0}^\infty\frac{m_j}{j!}t^j
                  \quad\text{对全部实 }t .
 \tag{46.5}
$$
由矩生成函数在零附近存在时唯一决定概率分布的经典定理，矩列 (46.2) 唯一决定 $S$ 的律。若另一非负随机变量具有相同整数矩，前述非负级数论证也给同样矩生成函数，故分布相同。这里没有把一般随机变量的“所有整数矩相同”未经条件地当作分布相同；必要的指数可积性已由矩增长式证明。

作为具体例子，当 $\alpha=1/2,\theta=0$，有 $c=1$，$m_j=j!/\Gamma(1+j/2)$。利用 Gamma 倍增公式，可与方差二的中心 Gaussian 变量的绝对值的矩逐项核对，从而确定此参数下 $S$ 是相应半正态分布。

## 习题

<div data-mb-exercise="ch46-ex01">

**练习 46.1。** 直接展开三阶上升阶乘 $u(u+1)(u+2)$，在增一时计算其增加量，并与引理46.1 的通式核对。

</div>

<div data-mb-exercise="ch46-ex02">

**练习 46.2。** 取 $\alpha=1/2,\theta=0$，根据 (46.2) 求 $S$ 的三、四阶矩。

</div>

<div data-mb-exercise="ch46-ex03">

**练习 46.3。** 证明 Gamma 比值 $\Gamma(t+\alpha)^2/[\Gamma(t)\Gamma(t+2\alpha)]\le1$ 对任意 $t>0$ 成立，并指出当 $\alpha>0$ 时为何严格。

</div>

<div data-mb-exercise="ch46-ex04">

**练习 46.4。** 若 $\alpha=1/2,\theta=0$ 且已观察到 $K_n=10$，用 (46.4) 和条件 Chebyshev 给 $\Pr(S=0\mid\mathcal F_n)$ 的上界。为什么这一有界时刻的上界本身尚不足以证明极限几乎必然正？

</div>

<div data-mb-exercise="ch46-ex05">

**练习 46.5。** 令 $G\sim N(0,2)$。直接用 Gamma 积分求 $\mathbb E|G|^j$，并证明它等于 $j!/\Gamma(1+j/2)$，从而核对本章末的半正态例子。

</div>

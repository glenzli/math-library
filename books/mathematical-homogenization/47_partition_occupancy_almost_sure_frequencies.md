# 第四十七章　各大小块的随机频率何时收敛到同一个确定谱

第四十五章求出了二参数可交换划分的平均块大小谱，即不同大小的平均块数之比。由于期望与随机除法不可随意交换，当时没有推出每份划分内部的块大小频率收敛。上一章证明归一化总块数的随机极限 $S$ 几乎必然正。本章进一步利用块计数的逐步更新和鞅噪声控制，证明每个固定大小的块数共享同一个随机归一化因子 $S$，因而以实际总块数归一化以后得到确定的大小频谱。

## 47.1　逐步块计数的真实随机递推

沿用 $0<\alpha<1,\theta>-\alpha$ 的预测规则，$K_n$ 表示全部块数，$M_{n,r}$ 表示大小恰为 $r$ 的块数。由 (44.1)，下一编号使大小为 $r$ 的某块增大一号的条件概率总和为 $(r-\alpha)M_{n,r}/(n+\theta)$。因此定义
$$
 b_r=r-\alpha,\qquad
 F_{n,r}=
 \begin{cases}
 \theta+\alpha K_n,&r=1,\\
 (r-1-\alpha)M_{n,r-1},&r\ge2
 \end{cases}
$$
则条件期望递推可统一写成
$$
 M_{n+1,r}=\left(1-\frac{b_r}{n+\theta}\right)M_{n,r}
          +\frac{F_{n,r}}{n+\theta}+\xi_{n+1,r},
 \tag{47.1}
$$
其中 $\xi_{n+1,r}=M_{n+1,r}-\mathbb E[M_{n+1,r}\mid\mathcal F_n]$，所以 $\mathbb E[\xi_{n+1,r}\mid\mathcal F_n]=0$。这是随机变量本身的恒等式；取无条件期望恰还原 (45.9)。

每次加入一个编号至多使某个固定 $M_{n,r}$ 改变一，变化可能为 $-1,0,1$。对 $r=1$，非零变化只来自新块出现或原单元素块长大；对 $r\ge2$，只来自大小 $r-1$ 或 $r$ 的已有块长大。故对每个固定 $r$，利用 $M_{n,r},M_{n,r-1}\le K_n$，
$$
 \mathbb E[\xi_{n+1,r}^2\mid\mathcal F_n]
  =\operatorname{Var}(M_{n+1,r}-M_{n,r}\mid\mathcal F_n)
  \le C_r\frac{1+K_n}{n+\theta}
 \tag{47.2}
$$
对某个依赖固定参数的常数 $C_r$ 成立；这是因为平方增量仅在上述非零变化事件上为一，条件方差至多条件二阶矩。由第四十五章 $\mathbb E K_n=O(n^\alpha)$，因此
$$
 \sum_{n\ge1}\frac{\mathbb E\xi_{n+1,r}^2}{(n+1)^{2\alpha}}
 <\infty
 \tag{47.3}
$$
因为大 $n$ 时每项至多为常数乘 $n^{-1-\alpha}$，而 $\alpha>0$。

## 47.2　为什么随机扰动在 $n^\alpha$ 尺度下消失

**引理 47.1（有界累积尺度的噪声）。** 对每个固定 $r$，有
$$
 \sum_{j=1}^{n-1}\xi_{j+1,r}=o(n^\alpha)
       \quad\text{几乎必然}.
 \tag{47.4}
$$

**证明。** 由条件均值零，$\sum_{j=1}^{n-1}\xi_{j+1,r}/(j+1)^\alpha$ 是鞅；不同增量在 $L^2$ 中正交，因为对较后一增量求较前历史的条件期望为零。由 (47.3)，这一鞅的二阶矩一致有界，所以平方可积鞅收敛定理给几乎必然收敛。应用 Kronecker 引理于确定性递增序列 $b_n=n^\alpha\to\infty$：若 $\sum z_n/b_n$ 收敛，则 $b_n^{-1}\sum_{j=1}^n z_j\to0$。为简要核对，写 $S_n=\sum_{j=1}^n z_j/b_j$，则 Abel 求和给
$$
 \frac1{b_n}\sum_{j=1}^n z_j
 =S_n-\sum_{j=1}^{n-1}\frac{b_{j+1}-b_j}{b_n}S_j.
$$
右端若 $S_n\to S$，第二项是总权趋于一的非负加权平均；固定有限前缀的权趋零，后缀项与 $S$ 的偏差可以任意小，故第二项趋于 $S$，等式右端趋零。对所述鞅差列逐样本应用此引理即得到 (47.4)。证毕。

然而 (47.1) 中并不是简单累积全部噪声，还包含每步乘法系数。因此需要把 (47.4) 转换成特定的加权噪声控制。

## 47.3　一个确定性标量递推引理

下面固定 $b>0$，$n_0$ 取充分大使每个 $n\ge n_0$ 有 $0\le a_n=1-b/(n+\theta)\le1$。设实数序列满足
$$
 m_{n+1}=a_nm_n+\frac{f_n}{n+\theta}+\xi_{n+1},
      \qquad n\ge n_0 .
$$
若 $f_n/n^\alpha\to F$ 及 $\sum_{j=n_0}^{n-1}\xi_{j+1}=o(n^\alpha)$，我们将得到
$$
 \frac{m_n}{n^\alpha}\longrightarrow\frac{F}{b+\alpha}.
 \tag{47.5}
$$

**引理 47.2（加权噪声与渐近追踪）。** 在上述条件下，(47.5) 成立。

**证明。** 引入无噪声的序列 $u_n$，它初值为 $u_{n_0}=m_{n_0}$、强迫项仍是同一个 $f_n$，满足 $u_{n+1}=a_nu_n+f_n/(n+\theta)$。两序列差的展开为
$$
 m_n-u_n=\sum_{j=n_0}^{n-1}w_{j,n}\xi_{j+1},\qquad
 w_{j,n}=\prod_{\ell=j+1}^{n-1}a_\ell .
$$
对固定 $n$，$w_{j,n}$ 随 $j$ 非减、在 $[0,1]$ 内且最后一项为一。令 $T_l=\sum_{j=n_0}^{l-1}\xi_{j+1}$，Abel 求和给
$$
 |m_n-u_n|
 \le |T_n|+\sum_{j=n_0}^{n-2}(w_{j+1,n}-w_{j,n})|T_{j+1}|
 \le2\max_{n_0\le l\le n}|T_l|.
$$
由 $T_l=o(l^\alpha)$，最后的最大值也是 $o(n^\alpha)$（先固定有限前缀，再对剩余所有 $l$ 用任意小常数乘 $l^\alpha$ 控制），所以两序列经归一化的差趋零。

再写 $v_n=u_n/n^\alpha$，则
$$
 v_{n+1}=\widetilde a_n v_n+
          \frac{n^\alpha}{(n+\theta)(n+1)^\alpha}\frac{f_n}{n^\alpha},
 \quad
 \widetilde a_n=\left(1-\frac{b}{n+\theta}\right)
                   \left(\frac n{n+1}\right)^\alpha.
$$
由一阶 Taylor 展开，$1-\widetilde a_n=(b+\alpha)/n+O(n^{-2})$，且第二项中 $f_n/n^\alpha$ 的系数为 $1/n+O(n^{-2})$。因此第二项写成 $(1-\widetilde a_n)d_n$，其中 $d_n\to F/(b+\alpha)$。令 $e_n=v_n-F/(b+\alpha)$，则
$e_{n+1}=\widetilde a_n e_n+(1-\widetilde a_n)\varepsilon_n$，$\varepsilon_n\to0$。因 $0\le\widetilde a_n<1$ 且 $\sum_n(1-\widetilde a_n)=\infty$，从任一固定时刻开始的乘积 $\prod\widetilde a_n\to0$。对任意 $\varepsilon>0$ 选 $N$ 使 $|\varepsilon_n|\le\varepsilon$ 对 $n\ge N$，迭代凸组合不等式得
$$
 |e_n|\le |e_N|\prod_{j=N}^{n-1}\widetilde a_j
       +\varepsilon\left(1-\prod_{j=N}^{n-1}\widetilde a_j\right).
$$
先令 $n\to\infty$，再令 $\varepsilon\downarrow0$，得 $e_n\to0$。结合噪声差的归一化极限，证明 (47.5)。证毕。

这里完全按确定性序列陈述，因而可以在任意一个满足相关极限的随机样本轨迹上使用它，不需要强迫项与噪声独立。

## 47.4　实际块大小谱的几乎必然极限

**定理 47.3（固定大小计数的极限）。** 对每个整数 $r\ge1$，
$$
 \frac{M_{n,r}}{n^\alpha}\longrightarrow q_r S
 \quad\text{几乎必然},\qquad
 q_r=\frac{\alpha\Gamma(r-\alpha)}{\Gamma(1-\alpha)r!}.
 \tag{47.6}
$$
而且全部固定 $r$ 的收敛能在同一满概率事件上同时成立。因上一章的 $S>0$ 几乎必然，若把实际块频率定义为 $p_{n,r}=M_{n,r}/K_n$（$r>n$ 时为零），则
$$
 \sum_{r\ge1}|p_{n,r}-q_r|\longrightarrow0
       \quad\text{几乎必然}.
 \tag{47.7}
$$

**证明。** 对每个固定 $r$，(47.4) 成立在某满概率事件上；取这些可数事件的交，再与 $K_n/n^\alpha\to S$ 且 $S>0$ 的事件取交，仍为满概率事件。以下固定其中一条样本轨迹。

$r=1$ 时 $F_{n,1}/n^\alpha=(\theta+\alpha K_n)/n^\alpha\to\alpha S$，而 $b_1=1-\alpha$。代入 (47.1) 与引理47.2，得到 $M_{n,1}/n^\alpha\to\alpha S$，即 $q_1=\alpha$。假设已证 $r-1$，则
$$
 F_{n,r}/n^\alpha
 \longrightarrow (r-1-\alpha)q_{r-1}S .
$$
应用引理47.2（$b_r+\alpha=r$），得到 $q_r S$，其中
$q_r=(r-1-\alpha)q_{r-1}/r$。以 $q_1=\alpha$ 迭代，再使用 Gamma 递推式，即 (47.6)。

因 $K_n/n^\alpha\to S>0$，相除后对每个固定 $r$ 得 $p_{n,r}\to q_r$。由第四十五章 $\sum_rq_r=1$，而每个 $n$ 的 $\sum_r p_{n,r}=1$。对任意 $\varepsilon>0$ 取 $R$ 使 $\sum_{r>R}q_r<\varepsilon$；在有限个 $1\le r\le R$ 的项上逐点收敛，亦使尾质量 $\sum_{r>R}p_{n,r}\to\sum_{r>R}q_r$。因此
$$
 \sum_{r\ge1}|p_{n,r}-q_r|
 \le\sum_{r\le R}|p_{n,r}-q_r|
    +\sum_{r>R}p_{n,r}+\sum_{r>R}q_r
$$
的上极限不超过 $2\varepsilon$，令 $\varepsilon\downarrow0$ 即得 (47.7)。证毕。

这增强了第四十五章的平均谱结论：现在不是用期望之比作为频率，而是实际随机划分内的块频率几乎必然收敛到同一确定分布。尽管总块数的尺度系数 $S$ 随样本轨迹变化，在除以真实块数之后，这个共同随机因子恰好消去。

## 习题

<div data-mb-exercise="ch47-ex01">

**练习 47.1。** 对 $r=1,2$ 分别写出 $M_{n,r}$ 非零增量的可能事件及其条件概率，核对 (47.2) 所用的方差上界。

</div>

<div data-mb-exercise="ch47-ex02">

**练习 47.2。** 证明 $\sum_{n\ge1}n^{-1-\alpha}$ 在本章参数范围内收敛，并说明为什么这使归一化鞅噪声具有一致的二阶矩界。

</div>

<div data-mb-exercise="ch47-ex03">

**练习 47.3。** 使用 (47.6) 的递推关系，从 $q_1=\alpha$ 推导 $q_2,q_3$，并在 $\alpha=1/2$ 时给出其具体数值。

</div>

<div data-mb-exercise="ch47-ex04">

**练习 47.4。** 若确定性递推 $m_{n+1}=(1-2/n)m_n+f_n/n$（$n\ge3$）中 $f_n/n^{1/2}\to5$，且没有噪声，应用引理47.2 求 $m_n/n^{1/2}$ 的极限。

</div>

<div data-mb-exercise="ch47-ex05">

**练习 47.5。** 从 (47.7) 证明任意有界函数 $g:\mathbb Z_{\ge1}\to\mathbb R$ 都满足 $\sum_r g(r)p_{n,r}\to\sum_r g(r)q_r$ 几乎必然。并解释为什么不能由这一结论直接得到对无界函数 $g(r)=r$ 的有限极限。

</div>

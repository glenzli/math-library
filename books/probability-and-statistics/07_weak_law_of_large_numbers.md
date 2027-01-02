# 第七章　弱大数定律

考虑公平硬币的独立重复试验。前一百次出现五十六次正面时，正面出现的相对频率与成功概率相差六个百分点。随试验次数增加，本章研究相对频率偏离其理论值至少给定误差的概率。绝对计数的误差与相对频率的误差必须区分。

仅有相对频率的期望不足以控制偏差概率。例如，将同一次伯努利试验的结果重复记录，得到的样本均值仍只取零或一，尽管其期望恒为二分之一。以下利用独立性、方差的可加性及概率不等式研究样本均值的集中性质。

## 独立性与方差的可加性

本章的实随机变量定义在同一概率空间 $(\Omega,\mathcal F,\mathbb P)$ 上。独立性的定义须涉及 Borel 集上的联合概率。对有密度的随机变量，单点事件的概率均为零，仅检验单点事件的乘积关系不足以判定独立性。

**定义 7.1（独立与同分布）。** 一族实随机变量称为独立的，如果任取有限个不同的下标 $i_1,\ldots,i_k$，再任取实直线上的 Borel 集 $B_1,\ldots,B_k$，都有
$$
\mathbb P\!\left(\bigcap_{j=1}^k\{X_{i_j}\in B_j\}\right)
=\prod_{j=1}^k\mathbb P(X_{i_j}\in B_j).
$$
Borel 集是由区间通过补与可列并生成的集合。若只要求上式对任意两个不同下标成立，称为两两独立。若对任意下标 $i,j$ 和任意 Borel 集 $B$，都有 $\mathbb P(X_i\in B)=\mathbb P(X_j\in B)$，称为同分布。独立与同分布同时成立时，称为独立同分布。

分别对独立变量施加 Borel 可测函数，所得变量仍独立：检验 $f_j(X_{i_j})\in B_j$ 时，只须在定义 7.1 中使用 Borel 集 $f_j^{-1}(B_j)$。平移、取正部及离散化近似均为此类变换。

为计算随机变量和的方差，需先确定乘积期望的分解条件。期望定义为关于概率测度的积分，不要求随机变量存在密度。沿用前文“期望与方差”中的有限取值公式：若 $H$ 只取有限多个值，则 $\mathbb E H=\sum_h h\,\mathbb P(H=h)$。对非负变量 $Z$，积分 $\mathbb E Z$ 是所有满足 $0\le H\le Z$ 的有限取值随机变量 $H$ 的期望的上确界。因此，若 $0\le U\le V$，则 $\mathbb E U\le\mathbb E V$。特别地，事件 $A$ 的指标函数 $\mathbf 1_A$ 的期望就是 $\mathbb P(A)$。

这里把积分线性作为先修：非负变量可作有限项相加和乘正常数，期望允许为 $+\infty$。证明见《测度与积分》第五章命题 5.5。可积的实值变量可分解为正、负部，其积分由两部分相减定义。对两个可积变量 $Z,W$，先用 $|Z+W|\le |Z|+|W|$ 得知和可积，再将恒等式 $(Z+W)^++Z^-+W^-=(Z+W)^-+Z^++W^+$ 逐项积分并整理，便得期望加法；乘实常数则直接用正、负部分的定义。因而有限个可积变量的实线性组合也满足线性。

**引理 7.2（非负期望的单调逼近）。** 设 $Z_m$ 和 $Z$ 是同一概率空间上的非负随机变量。若 $Z_m$ 逐点递增到 $Z$，则 $\mathbb E Z_m$ 递增到 $\mathbb E Z$，允许极限为 $+\infty$。

**证明。** 积分单调性给出 $\mathbb E Z_m\le\mathbb E Z$。为得到反向的极限不等式，任取有限取值变量 $0\le H\le Z$ 和常数 $0<c<1$。事件 $A_m=\{Z_m\ge cH\}$ 递增，其并集是全空间：在 $H>0$ 处，极限至少是 $H>cH$；在 $H=0$ 处，不等式一直成立。递增事件的概率趋于其并集的概率，这是因为可把并集拆成首个事件和逐次新增的互不相交部分。对 $A_m\cap\{H=h\}$ 使用这一事实，再按 $H$ 的各个取值求和，得到 $\mathbb E(H\mathbf 1_{A_m})\to\mathbb E H$。由于 $Z_m\ge cH\mathbf 1_{A_m}$，有 $\lim_m\mathbb E Z_m\ge c\,\mathbb E H$。令 $c$ 升到 $1$，再对 $H$ 取上确界，即得结论。

将引理 7.2 应用于定义 6.7 的递增有限值近似，就得知这些近似的期望极限等于本章使用的简单函数积分上确界。因此两章采用的是同一个非负期望。

有限二阶矩保证均值和方差有限：$2|Z|\le1+Z^2$，而 $(Z-\mathbb E Z)^2\le 2Z^2+2(\mathbb E Z)^2$。反过来，若均值 $\mu$ 与方差 $\mathbb E[(Z-\mu)^2]$ 都有限，则由 $Z^2\le 2(Z-\mu)^2+2\mu^2$ 可知二阶矩有限。

**引理 7.3（独立变量的乘积期望）。** 设 $U,V$ 是同一概率空间上独立的实随机变量，且 $\mathbb E(U^2),\mathbb E(V^2)<\infty$。则 $UV$ 可积，并且 $\mathbb E(UV)=(\mathbb E U)(\mathbb E V)$。

**证明。** 由 $2|UV|\le U^2+V^2$，乘积可积。先设 $U,V$ 非负且只取有限多个值。对每组可能的取值 $u,v$，用定义 7.1 的单点事件条件可得
$$
\begin{aligned}
\mathbb E(UV)
&=\sum_{u,v}uv\,\mathbb P(U=u,V=v)\\
&=\left(\sum_u u\,\mathbb P(U=u)\right)
  \left(\sum_v v\,\mathbb P(V=v)\right).
\end{aligned}
$$
对一般的非负变量，令 $g_m(z)=2^{-m}\lfloor 2^m\min(z,m)\rfloor$，其中 $z\ge0$，$m$ 为正整数。该函数是在截断后按步长为 $2^{-m}$ 的网格作向下取整。截断上限逐步提高，旧网格点又都在新网格中，所以 $g_m(z)$ 递增；当 $m\ge z$ 时，舍入误差小于 $2^{-m}$，所以极限是 $z$。这些函数的取值有限，每个取值的原像都是 Borel 集。于是 $g_m(U),g_m(V)$ 独立，可用上面的有限求和公式。它们及其乘积都非负并逐点递增到相应的极限。由引理 7.2，等式两边取极限，便得到非负情形的结论。

最后写 $U=U^+-U^-$，其中 $U^+=\max(U,0)$，$U^-=\max(-U,0)$，对 $V$ 也作同样分解。每个 $U$ 的正部或负部都与每个 $V$ 的正部或负部独立，并且都有有限二阶矩。展开 $UV$，对四项用非负情形和积分线性，得到 $(\mathbb E U^+-\mathbb E U^-)(\mathbb E V^+-\mathbb E V^-)$，即所求。

**命题 7.4（和与均值的期望、方差）。** 设 $n\ge1$，$X_1,\ldots,X_n$ 是同一概率空间上两两独立的实随机变量，各有有限二阶矩。记 $\mu_i=\mathbb E X_i$，$\sigma_i^2=\operatorname{Var}(X_i)$，$S_n=\sum_{i=1}^nX_i$，$\bar X_n=S_n/n$。则两者都有有限二阶矩，且
$$
\begin{aligned}
\mathbb E S_n&=\sum_{i=1}^n\mu_i,
&\operatorname{Var}(S_n)&=\sum_{i=1}^n\sigma_i^2,\\
\mathbb E\bar X_n&=\frac1n\sum_{i=1}^n\mu_i,
&\operatorname{Var}(\bar X_n)&=\frac1{n^2}\sum_{i=1}^n\sigma_i^2.
\end{aligned}
$$

**证明。** 展开 $S_n^2$，对每个交叉项用 $2X_iX_j\le X_i^2+X_j^2$，得 $S_n^2\le n\sum_iX_i^2$。所以 $S_n$ 和 $\bar X_n$ 的二阶矩都有限，两个期望公式由积分线性得到。令 $Y_i=X_i-\mu_i$，则 $\mathbb E Y_i=0$，$\mathbb E(Y_i^2)=\sigma_i^2$。不同下标的 $Y_i,Y_j$ 仍独立，由引理 7.3，$\mathbb E(Y_iY_j)=0$。因此
$$
\operatorname{Var}(S_n)
=\mathbb E\!\left[\left(\sum_iY_i\right)^2\right]
=\sum_i\mathbb E(Y_i^2)+2\sum_{i<j}\mathbb E(Y_iY_j)
=\sum_i\sigma_i^2.
$$
将随机变量的和除以 $n$，其中心化后的平方除以 $n^2$，于是得到均值的方差公式。

若每次观测的方差相同，和的方差随 $n$ 成正比，但平均量的方差只有单次方差的 $1/n$。以下利用这一方差公式估计样本均值的偏差概率。

## Markov 不等式与 Chebyshev 不等式

**命题 7.5（Markov 不等式与 Chebyshev 不等式）。** 若 $Z$ 是期望有限的非负随机变量，则对任意 $t>0$，
$$
\mathbb P(Z\ge t)\le \frac{\mathbb E Z}{t}.
$$
若 $Y$ 是有有限二阶矩的实随机变量，均值为 $m=\mathbb E Y$，则对任意 $\varepsilon>0$，
$$
\mathbb P(|Y-m|\ge\varepsilon)
\le \frac{\operatorname{Var}(Y)}{\varepsilon^2}.
$$

**证明。** 在 $\{Z\ge t\}$ 上，$Z\ge t$；在事件外，$Z\ge0$。所以 $Z\ge t\mathbf 1_{\{Z\ge t\}}$。由积分单调性、正倍数线性和指标函数的期望公式，$\mathbb E Z\ge t\mathbb P(Z\ge t)$。除以 $t$ 即得第一式。再取 $Z=(Y-m)^2$ 和 $t=\varepsilon^2$。此时 $Z$ 非负且期望有限，事件 $\{Z\ge t\}$ 正是 $\{|Y-m|\ge\varepsilon\}$，故第一式给出第二式。

方差为零时，对每个正整数 $k$，事件 $\{|Y-m|\ge 1/k\}$ 的概率都是零。这些事件的并就是 $\{Y\ne m\}$，所以 $Y$ 以概率 $1$ 等于 $m$。方差不为零时，若所得上界大于 $1$，则该估计不能改进概率至多为 $1$ 的平凡上界。

## 弱大数定律与样本比例

**定义 7.6（依概率收敛）。** 设 $Y_1,Y_2,\ldots$ 与 $Y$ 是同一概率空间上的实随机变量。若对每个 $\varepsilon>0$，
$$
\lim_{n\to\infty}\mathbb P(|Y_n-Y|\ge\varepsilon)=0,
$$
则称 $Y_n$ 依概率收敛于 $Y$，记作 $Y_n\xrightarrow{\mathbb P}Y$。也可把定义写成严格大于：严格大于 $\varepsilon$ 的事件包含于大于等于 $\varepsilon$ 的事件，后者又包含于严格大于 $\varepsilon/2$ 的事件。

**定理 7.7（弱大数定律，有限方差情形）。** 设 $X_1,X_2,\ldots$ 是同一概率空间上独立同分布的实随机变量，且 $\mathbb E(X_1^2)<\infty$。记 $\mu=\mathbb E X_1$、$\sigma^2=\operatorname{Var}(X_1)$ 和 $\bar X_n=n^{-1}\sum_{i=1}^nX_i$。则对每个正整数 $n$ 和每个 $\varepsilon>0$，
$$
\mathbb P(|\bar X_n-\mu|\ge\varepsilon)
\le\frac{\sigma^2}{n\varepsilon^2}.
$$
因此 $\bar X_n\xrightarrow{\mathbb P}\mu$，这里把 $\mu$ 看成常值随机变量。

**证明。** 同分布给出相同的一、二阶矩：对各变量的正部、负部和平方，用引理 7.3 证明中的有限值函数 $g_m$ 逼近。每级逼近的期望由分布决定，再由引理 7.2 取极限。因此每项的均值和方差都是 $\mu$ 和 $\sigma^2$。独立蕴含两两独立，命题 7.4 给出 $\mathbb E\bar X_n=\mu$ 和 $\operatorname{Var}(\bar X_n)=\sigma^2/n$。对 $\bar X_n$ 用命题 7.5 的 Chebyshev 不等式，得到所述上界。固定任意 $\varepsilon>0$，上界随 $n\to\infty$ 趋于零，满足定义 7.6。

**例题 7.8（伯努利样本比例的偏差概率界）。** 对任意 $p\in[0,1]$，设每次试验成功时记 $X_i=1$、失败时记 $X_i=0$，成功概率为 $p$，各次试验独立。给出 $n$ 次试验的成功比例 $\hat p_n$ 的误差界，并用它回答公平硬币抛一万次的问题。

**解。** $\hat p_n=\bar X_n$。由于 $X_i^2=X_i$，有 $\mathbb E X_i=p$，且 $\operatorname{Var}(X_i)=p-p^2=p(1-p)$。由定理 7.7，对 $n\ge1$、$\varepsilon>0$，
$$
\mathbb P(|\hat p_n-p|\ge\varepsilon)
\le\frac{p(1-p)}{n\varepsilon^2}
\le\frac{1}{4n\varepsilon^2},
$$
最后一步用到 $p(1-p)=1/4-(p-1/2)^2$。公平硬币取 $p=1/2$、$n=10000$、$\varepsilon=0.05$，上界是 $0.01$。因此，正面出现的相对频率偏离二分之一至少五个百分点的概率不超过百分之一；该数值是概率上界而非精确值。若 $p=0$ 或 $p=1$，比例在每个样本量下都以概率 $1$ 等于 $p$，第一个上界正好是零。

**反例 7.9（同分布但不独立的样本序列）。** 令 $B$ 是成功概率为 $1/2$ 的伯努利变量，对每个 $i\ge1$ 都取 $X_i=B$。这些变量同分布，均值为 $1/2$，方差为 $1/4$。但 $\mathbb P(X_1=1,X_2=1)=1/2\ne 1/4$，不满足定义 7.1。无论 $n$ 多大，$\bar X_n=B$，所以 $\mathbb P(|\bar X_n-1/2|\ge1/2)=1$。只保留同分布和有限方差，不能保证样本均值依概率收敛到共同均值。

## 几乎处处收敛、均方收敛与依概率收敛

**定义 7.10（几乎处处收敛与均方收敛）。** 设 $Y_1,Y_2,\ldots$ 与 $Y$ 是同一概率空间上的实随机变量。

- 若有一个概率为 $1$ 的事件 $A$，使得对每个 $\omega\in A$ 都有 $Y_n(\omega)\to Y(\omega)$，称为**几乎处处收敛**。在这样的 $\omega$ 上，对任意 $\varepsilon>0$，存在整数 $N$，使所有 $n\ge N$ 的误差都小于 $\varepsilon$。该整数可以依赖于 $\omega$ 和 $\varepsilon$。
- 若 $Y$ 与每个 $Y_n$ 都有有限二阶矩，且 $\mathbb E[(Y_n-Y)^2]\to0$，称为**均方收敛**。

**命题 7.11（两种收敛都蕴含依概率收敛）。** 对同一概率空间上的实随机变量序列 $Y_n$ 和实随机变量 $Y$，若 $Y_n$ 均方收敛于 $Y$，或者 $Y_n$ 几乎处处收敛于 $Y$，则 $Y_n\xrightarrow{\mathbb P}Y$。几乎处处收敛的情形不要求有限矩。

**证明。** 均方收敛时，对平方误差用命题 7.5 的 Markov 不等式，误差至少为 $\varepsilon$ 的概率至多是 $\mathbb E[(Y_n-Y)^2]/\varepsilon^2$，因而趋于零。

几乎处处收敛时，固定 $\varepsilon>0$，令 $A_m=\bigcup_{n\ge m}\{|Y_n-Y|\ge\varepsilon\}$。这些事件递减，其交集表示误差无穷多次达到或超过 $\varepsilon$。在收敛的每个结果上，这不可能发生，所以交集的概率为零。对补事件使用引理 7.2 证明中的递增事件概率性质，可得 $\mathbb P(A_m)\to0$。而 $\{|Y_n-Y|\ge\varepsilon\}\subseteq A_n$，故也有依概率收敛。

**反例 7.12（几乎处处收敛不蕴含均方收敛）。** 设 $U$ 在 $(0,1)$ 上均匀分布，令 $Y_n=\sqrt n\,\mathbf 1_{\{U\le1/n\}}$。对每个 $U>0$ 的结果，当 $n>1/U$ 时，$Y_n$ 就一直为零。因此 $Y_n$ 几乎处处收敛于零，也依概率收敛于零。然而 $\mathbb E(Y_n^2)=n\mathbb P(U\le1/n)=1$，并不均方收敛于零。练习 7.5 给出另一方向的区分：均方收敛也未必是几乎处处收敛。

在定理 7.7 中，$\mathbb E[(\bar X_n-\mu)^2]=\sigma^2/n$，所以实际上得到了均方收敛。然而，均方收敛和依概率收敛本身均不蕴含几乎处处收敛。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1（线性无偏估计量的最优权重）。** 设独立的实随机变量 $X,Y$ 都有有限二阶矩，且 $\mathbb E X=\mathbb E Y=\theta$，$\operatorname{Var}(X)=1$，$\operatorname{Var}(Y)=4$。对 $a\in\mathbb R$，令 $T_a=aX+(1-a)Y$。求 $\mathbb E T_a$ 及其估计 $\theta$ 的均方误差 $\mathbb E[(T_a-\theta)^2]$，并求使均方误差最小的 $a$。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2（Chebyshev 不等式的最优性）。** 给定 $a>0$ 和 $v\ge0$。在所有均值为零、方差为 $v$ 的实随机变量 $Z$ 中，求 $\mathbb P(|Z|\ge a)$ 的最大可能值，并给出取到该值的分布。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3（未知成功概率下的样本量界）。** 设 $\hat p_n$ 是 $n$ 次独立伯努利试验的成功比例，公共成功概率 $p\in[0,1]$ 未知。用例题 7.8 中不依赖 $p$ 的上界，求最小的整数门槛 $n_0$，使这个上界对所有 $n\ge n_0$ 都能保证 $\mathbb P(|\hat p_n-p|\ge0.03)\le0.05$。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4（两两独立与相互独立）。** 设 $U_1,V_1,U_2,V_2,\ldots$ 相互独立，都是成功概率为 $1/2$ 的伯努利变量。对每个 $k\ge1$，令 $X_{3k-2}=U_k$，$X_{3k-1}=V_k$，$X_{3k}=\mathbf 1_{\{U_k\ne V_k\}}$。证明 $X_1,X_2,\ldots$ 同分布且两两独立，但不是独立的。证明它们的样本均值仍依概率收敛于 $1/2$。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5（均方收敛不蕴含几乎处处收敛）。** 设 $U$ 在 $[0,1)$ 上均匀分布。将每个正整数 $n$ 唯一写成 $n=2^k+j$，其中 $k\ge0$、$0\le j<2^k$ 都是整数。令
$$
Y_n=\mathbf 1_{\{j2^{-k}\le U<(j+1)2^{-k}\}}.
$$
证明 $Y_n$ 均方收敛且依概率收敛于零，但不几乎处处收敛于零。

</div>

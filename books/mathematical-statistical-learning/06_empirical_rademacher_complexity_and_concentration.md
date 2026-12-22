# 第六章　随机符号怎样量出一类实值规则的灵活性

第五章把一条规则在观测上的对错写成一列零和一，然后数可能出现多少列。换成实值损失，这张清单不一定数得完：即使只有两个观测，线性打分也可能在两处同时取无穷多组数。但可实现的数值多，并不必然表示它们能迎合每一种变化。两条几乎重合的打分曲线，会产生很多略有不同的读数，却很难在某条记录上升高、在另一条记录上同时降低。可以给每个观测独立发一个正负号，再让规则尽量往这些符号指定的方向打分。若连随机给的方向都能逐条贴上，这类规则就有很强的追随能力；如果只能整体抬高或压低，正负号经常会互相抵消。

## 6.1 固定观测，只让符号随机

设 $(\mathcal Z,\mathcal A)$ 为可测空间，$\mathcal F$ 为事先固定的非空可数可测函数族，且每个 $f\in\mathcal F$ 都取值于同一有限区间 $[a,b]$。样本 $S=(Z_1,\ldots,Z_n)$ 由 $n\ge1$ 个独立同分布的 $P$ 观测组成。沿用第五章的记号，$Pf$ 是总体平均，$P_nf=n^{-1}\sum_i f(Z_i)$ 是样本平均。可数性保证下列各上确界可测；在具体参数类中也可用可数稠密子族，只要核实上确界不变。

**定义 6.1（经验 Rademacher 复杂度）。** 给定样本 $S$，取与样本独立的公平符号 $\sigma_1,\ldots,\sigma_n$，相互独立且分别取 $\pm1$。定义
$$
\widehat{\mathfrak R}_S(\mathcal F)
=\mathbb E_\sigma\sup_{f\in\mathcal F}\frac1n\sum_{i=1}^n\sigma_i f(Z_i),
\qquad
\mathfrak R_n(\mathcal F)
=\mathbb E_S\widehat{\mathfrak R}_S(\mathcal F).
\tag{6.1}
$$
先在手头 $S$ 上优化，再对符号取平均；把这两个操作交换，每条固定函数的随机和都只有零均值。定义 (6.1) 不在求和外加绝对值。

若对所有函数加同一个固定函数 $g$，上确界只增加 $n^{-1}\sum_i\sigma_i g(Z_i)$，这项均值为零，所以经验复杂度不变。负号变换也不改变它：把 $\mathcal F$ 换为 $-\mathcal F$，等价于把符号同时取反。任取类内一条固定函数，其随机和的期望是零，故上确界的期望非负。这些性质依赖所选定义。比如单函数类的经验复杂度是零，但如果把求和变成绝对值，单个非零函数一般就不再有零复杂度。

**例题 6.2（重复的一份特征，与两份正交特征）。** 对欧氏空间输入 $x\in\mathbb R^d$，取线性打分 $f_w(x)=\langle w,x\rangle$，限制 $\|w\|_2\le r$。对给定 $n$ 条输入 $x_i$，有
$$
\widehat{\mathfrak R}_S(\mathcal F)
=\frac{r}{n}\mathbb E_\sigma\left\|\sum_i\sigma_i x_i\right\|_2
\le \frac{r}{n}\sqrt{\sum_i\|x_i\|_2^2}.
\tag{6.2}
$$

**解。** 给定符号，令 $v=\sum_i\sigma_i x_i$。若 $v\ne0$，给 $w$ 取与 $v$ 同方向、范数为 $r$ 就可达到 Cauchy–Schwarz 给出的上界，若 $v=0$，上确界同样是 $r\|v\|_2=0$。因此得到等式，且把闭球换为其可数稠密子集不会改变上确界，因为得分对 $w$ 连续。取平方期望时，$i\ne j$ 的 $\mathbb E(\sigma_i\sigma_j)=0$，所以 $\mathbb E_\sigma\|v\|_2^2=\sum_i\|x_i\|_2^2$；再用 Cauchy–Schwarz 即得上界。

若 $n=2$、$\|x_i\|_2=1$ 且方向正交，随机向量的范数恒为 $\sqrt2$，故复杂度为 $r/\sqrt2$。若 $x_1=x_2$，两符号异号时抵消，同号时范数为 $2$，所以复杂度为 $r/2$。这两个样本的样本量、每条输入的范数和允许的参数范围全相同，但对随机方向作出不同回应。

## 6.2 用独立副本把总体换成可交换的两列

**命题 6.3（单侧期望对称化）。** 在定义 6.1 的条件下，
$$
\mathbb E_S\sup_{f\in\mathcal F}(Pf-P_nf)
\le 2\mathfrak R_n(\mathcal F),\qquad
\mathbb E_S\sup_{f\in\mathcal F}(P_nf-Pf)
\le 2\mathfrak R_n(\mathcal F).
\tag{6.3}
$$

**证明。** 另取与 $S$ 独立的同分布样本 $S'$，记其平均为 $P'_n f$。给定 $S$，每个 $Pf$ 都等于 $\mathbb E_{S'}P_n'f$。先取副本期望再取上确界，不大于先取上确界再平均，所以
$$
\mathbb E_S\sup_f(Pf-P_nf)\le
\mathbb E_{S,S'}\sup_f(P_n'f-P_nf).
$$
现在对每对 $(Z_i,Z_i')$ 按独立符号随机交换。各对的联合分布不变，因而右侧等于 $\mathbb E_{S,S',\sigma}\sup_f n^{-1}\sum_i \sigma_i(f(Z_i')-f(Z_i))$。对于每组数据和符号，拆开求和的两部分，再分别取上确界，只会增大。第一部分的平均是 $\mathfrak R_n(\mathcal F)$，第二部分因符号可整体取反也是同一个量。得到第一式；用 $-\mathcal F$ 替换 $\mathcal F$ 并用符号对称性，得到第二式。$\square$

第五章交换后数不同标记模式，这里不数模式，直接保留规则能跟上随机符号的程度。这也是为什么 (6.3) 是先对样本平均的结论。我们还需要知道，换掉一个观测时，手头算出的复杂度和总体偏差可能动多少。

## 6.3 换掉一条观测，整条证书变多少

下面用一个有界差分估计。设 $X_1,\ldots,X_n$ 独立，$G(X_1,\ldots,X_n)$ 有界且可测。若只换第 $i$ 个坐标，$G$ 至多改变 $c_i\ge0$，且 $\sum_i c_i^2>0$，则对 $u>0$，
$$
\Pr(G-\mathbb EG\ge u)\le \exp\!\left(-\frac{2u^2}{\sum_i c_i^2}\right).
\tag{6.4}
$$
为看清常数，记 $G_i=\mathbb E[G\mid X_1,\ldots,X_i]$（$G_0=\mathbb EG$）。固定前 $i-1$ 项后，把尚未读到的坐标按独立分布积分，仍保留第 $i$ 个坐标改变至多 $c_i$ 的性质。所以 $G_i-G_{i-1}$ 在条件下均值为零，取值区间宽度至多 $c_i$。若 $D$ 是任一这样的中心化变量，$\psi(s)=\ln\mathbb E e^{sD}$ 的二阶导数是按权重 $e^{sD}$ 重加权后 $D$ 的方差。重加权不改变取值区间，而区间中点到各取值的距离不超过 $c_i/2$，故 $\psi''(s)\le c_i^2/4$。由 $\psi(0)=\psi'(0)=0$ 得 $\mathbb E e^{sD}\le e^{s^2c_i^2/8}$（$s\ge0$）。将此用于各条件增量，逐次条件化，得 $\mathbb E e^{s(G-\mathbb EG)}\le e^{s^2\sum_i c_i^2/8}$。再用 Markov 不等式并取 $s=4u/\sum_i c_i^2$ 即得 (6.4)。若所有 $c_i=0$，逐坐标替换表明 $G$ 根本不变，此时上尾概率为零。

**定理 6.4（利用手头样本的统一偏差界）。** 在定义 6.1 的条件下，令 $B=b-a\ge0$。对每个 $0<\delta<1$，以至少 $1-\delta$ 的概率，同时对所有 $f\in\mathcal F$ 有
$$
Pf\le P_nf+2\widehat{\mathfrak R}_S(\mathcal F)
     +3B\sqrt{\frac{\ln(1/\delta)}{2n}}.
\tag{6.5}
$$
若须同时控制相反方向，则以至少 $1-\delta$ 的概率
$$
\sup_{f\in\mathcal F}|Pf-P_nf|
\le 2\widehat{\mathfrak R}_S(\mathcal F)
     +3B\sqrt{\frac{\ln(2/\delta)}{2n}}.
\tag{6.6}
$$

**证明。** 记 $D(S)=\sup_f(Pf-P_nf)$。换掉一个样本，由于每条函数取值落在 $[a,b]$，其经验平均最多改 $B/n$；再取上确界时这仍是改变量上界。同样，固定任意符号，(6.1) 的上确界因换一份观测最多改 $B/n$，取符号平均后这个上界仍成立。于是
$$
G(S)=D(S)-2\widehat{\mathfrak R}_S(\mathcal F)
$$
每次替换至多改 $3B/n$，而 (6.3) 保证 $\mathbb EG(S)\le0$。若 $B>0$，将这些差分代入 (6.4)，得 (6.5)。$B=0$ 时所有函数常值相同，两边偏差和经验复杂度都为零，结论显然。再对 $\mathcal F,-\mathcal F$ 各用失效概率 $\delta/2$，注意二者经验复杂度一样，合并得 (6.6)。$\square$

这是把同一个偏差界交给全部函数，所以事后才从类中挑出一条也能用。条件是类在抽样前已经定好，不是先看数据，再用它来发明一套没有被原类覆盖的规则。Rademacher 复杂度之所以有用，正在于同样的随机符号计算还能传到合页或间隔损失上；下一章会证明怎样传。风险界的结构可并读 [Bartlett 与 Mendelson 的原论文](https://www.jmlr.org/papers/v3/bartlett02a.html)。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1（绝对值放错位置会怎样）。** 在任意固定的两个观测上，先对单函数类 $\{1\}$ 求式 (6.1)，并求若将随机和改为绝对值后的答案。再对常数函数类 $\{0,1\}$ 求定义 (6.1) 的复杂度。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2（有限清单仍可以控制）。** 对固定样本，假定函数族所形成的取值向量 $v=(f(Z_1),\ldots,f(Z_n))$ 共 $M$ 个，且每个 $\|v\|_2\le R$。证明 $\widehat{\mathfrak R}_S(\mathcal F)\le(R/n)\sqrt{2\ln M}$。提示：对任意 $s>0$ 用最大值的指数不超过指数和，再用 Jensen 不等式与 $\cosh u\le e^{u^2/2}$。对两个向量 $(1,0,0)$、$(0,1,0)$，另求精确的经验复杂度。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3（四个重复输入与四个正交输入）。** 对例题 6.2 的半径 $r$ 线性类，取四个单位向量。若四条输入都相同，求准确经验复杂度；若四条彼此正交，再求一次。不要只使用上界 (6.2)。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4（权重不等，替换的代价也不同）。** 设 $Z_i$ 独立同服从 $P$，固定函数 $f$ 的值都在长度为 $B>0$ 的区间里。选固定权重 $w_i\ge0$、$\sum_iw_i=1$，用 $T=\sum_iw_if(Z_i)$ 估计 $Pf$。用式 (6.4) 给出双侧尾界，并在所有这类权重中找出使所得界最小的权重。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5（经验复杂度本身也会波动）。** 用有界差分估计证明
$$
\Pr\left(\left|\widehat{\mathfrak R}_S(\mathcal F)-\mathfrak R_n(\mathcal F)\right|
       >B\sqrt{\frac{\ln(2/\delta)}{2n}}\right)\le\delta.
$$
当 $B=1,n=200,\delta=0.10$ 且读到 $\widehat{\mathfrak R}_S=0.025$ 时，给出这条不等式产生的非负区间。

</div>
